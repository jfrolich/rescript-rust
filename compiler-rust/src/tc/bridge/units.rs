//! The new checker beside today's: the worker of a thread, and the units
//! today's checker knows as segments (CHECKER_REWRITE.md 10.19).

use super::from_old::published_segment;
use crate::cmi::persistent_env::PersistentEnv;
use crate::cmi::portable_types::{PortablePersStruct, serialize_pers_struct};
use crate::fast_hash::AHashMap;
use crate::tc::Stop;
use crate::tc::scope::UnitSource;
use crate::tc::segment::Segment;
use crate::tc::unit::{Checked, Items, Unit, Worker};
use crate::types::context::TypeContext;
use crate::types::thread_store::build_generation;
use crate::types::typemod::{deprecated_of_sig, deprecated_of_str};
use std::cell::RefCell;
use std::sync::Arc;

/// What a thread keeps from unit to unit of one build. A new build converts its
/// units again, so the segments of the last one are let go with its worker.
struct Kept {
    generation: u64,
    worker: Worker,
    /// The units that no compilation of this process registered, by the file
    /// each was loaded from and its name: a build reads a file as it is once.
    /// Every environment loads such a unit anew; converted anew too, it would be
    /// another segment to the worker, and a row of its tables, for each unit
    /// that names it. A map because a file has no index.
    loaded: AHashMap<(String, String), Arc<Segment>>,
}

thread_local! {
    /// Read twice a unit, and only when the new checker is asked for.
    static KEPT: RefCell<Option<Box<Kept>>> = const { RefCell::new(None) };
}

/// The units an environment finds. It and its context are the new checker's
/// own: nothing it reads is an import or a loaded unit of today's checker.
/// Both are made for the first unit read, so a unit that declines before has
/// neither.
struct EnvUnits<'k, F> {
    make: F,
    loaded: &'k mut AHashMap<(String, String), Arc<Segment>>,
    env: Option<(TypeContext, PersistentEnv)>,
    /// The first unit that could not be converted.
    failed: Option<String>,
}

impl<F: Fn() -> (TypeContext, PersistentEnv)> UnitSource for EnvUnits<'_, F> {
    /// A unit an in-process build registered is its published form, converted
    /// once a build. Any other (a `.cmi`, a source) is loaded for each unit that
    /// asks, and converted once a build and thread.
    fn segment(&mut self, name: &str) -> Option<Arc<Segment>> {
        let (ctx, env) = self.env.get_or_insert_with(&self.make);
        let (published, file) = match env.published_unit(name) {
            Some(published) => (published, None),
            None => {
                let loaded = env.find_pers_struct(name, ctx)?;
                let file = (loaded.ps_filename.clone(), loaded.ps_name.clone());
                if let Some(segment) = self.loaded.get(&file) {
                    return Some(segment.clone());
                }
                (
                    Arc::new(serialize_pers_struct(&loaded, ctx, None)),
                    Some(file),
                )
            }
        };
        self.converted(&published, file)
    }

    /// The entry of the registry; without one the unit is compiled alone, and its
    /// interface is a file like any other.
    fn interface(&mut self, name: &str) -> Option<Arc<Segment>> {
        let (_, env) = self.env.get_or_insert_with(&self.make);
        match env.published_interface(name) {
            Some(published) => self.converted(&published, None),
            None => self.segment(name),
        }
    }
}

impl<F: Fn() -> (TypeContext, PersistentEnv)> EnvUnits<'_, F> {
    /// A published unit as a segment; `file` when it was loaded from one.
    fn converted(
        &mut self,
        published: &Arc<PortablePersStruct>,
        file: Option<(String, String)>,
    ) -> Option<Arc<Segment>> {
        let (ctx, _) = self.env.get_or_insert_with(&self.make);
        match published_segment(published, ctx) {
            Ok(segment) => {
                if let Some(file) = file {
                    self.loaded.insert(file, segment.clone());
                }
                Some(segment)
            }
            Err(error) => {
                self.failed.get_or_insert(error);
                None
            }
        }
    }
}

/// Check `unit` with the worker of this thread; `env` makes the environment
/// today's checker starts the unit with, in a type context of its own. The
/// outer error is a unit that could not be converted, which is a fault of the
/// bridge and no answer.
///
/// `read` is given a unit checked to its end, still held by the worker, and the text of
/// its `@@deprecated`; the worker is free again when it returns (decision 161). Cost:
/// `Worker::check_unit` and `read`; for a unit that names another, one call of `env`,
/// whose environment and type context are dropped with the answer; the load of
/// each unit it names that is not in the registry.
pub(crate) fn check_unit<R>(
    unit: &Unit<'_>,
    env: impl Fn() -> (TypeContext, PersistentEnv),
    read: impl FnOnce(&mut Checked<'_>, Option<&str>) -> R,
) -> Result<Result<R, Stop>, String> {
    let generation = build_generation();
    // Taken out while it is used: a check that panics leaves no worker.
    let mut kept = match KEPT.take() {
        Some(kept) if kept.generation == generation => kept,
        _ => Box::new(Kept {
            generation,
            worker: Worker::new(),
            loaded: AHashMap::default(),
        }),
    };
    let Kept { worker, loaded, .. } = &mut *kept;
    let mut units = EnvUnits {
        make: env,
        loaded,
        env: None,
        failed: None,
    };
    // Where reading it raises, today's checker raises when it publishes
    // (compiler/ml/typemod.ml:1825): the unit is accepted, and no text of it is
    // made to compare with.
    let deprecated = match unit.items {
        Items::Implementation(items) => deprecated_of_str(unit.arena, items),
        Items::Interface(items) => deprecated_of_sig(unit.arena, items),
    };
    let deprecated = deprecated.unwrap_or_default();
    let answer = worker.check_unit(unit, &mut units);
    // A context holds the thread's store of tables while it lives. `read` makes the
    // context of the tree, which would get an empty store, and open every unit from nothing.
    units.env = None;
    let answer = answer.map(|mut checked| read(&mut checked, deprecated.as_deref()));
    let failed = units.failed.take();
    KEPT.set(Some(kept));
    match failed {
        Some(error) => Err(error),
        None => Ok(answer),
    }
}

/// How many units the worker of this thread has read, of this build.
#[cfg(test)]
pub(crate) fn units_read() -> usize {
    KEPT.with_borrow(|kept| {
        kept.as_ref()
            .map_or(0, |kept| kept.worker.scopes.units.len())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
    use crate::context::IdGenerator;
    use crate::driver::{CompilerOptions, compile_source_in_process};
    use crate::ident::UNIT_STAMP_OFFSET;

    /// A unit typed from its source is no published one: an item it copied from
    /// another unit and one of its own come out with two stamps.
    #[test]
    fn a_unit_typed_from_its_source_gets_published_stamps() {
        let options = CompilerOptions {
            nopervasives: true,
            ..Default::default()
        };
        let mut registry = ModuleRegistry::new();
        let text = "module Sub = {type a = int\ntype b = int\ntype c = int\ntype d = int}";
        let copied =
            compile_source_in_process(text, "A.res", "A", &options, &registry, false, None)
                .unwrap();
        let info = InMemoryModuleInfo::new("A.res".into(), true, Default::default(), false);
        registry.register_module_arc("A", copied.pers_struct.unwrap(), info);
        let directory = tempfile::tempdir().unwrap();
        let file = directory.path().join("P.res");
        let own = "type p = int\ntype q = int\ntype r = int\ntype s = int\ntype t = int\n";
        std::fs::write(&file, format!("open A\n{own}module type T = module type of Sub")).unwrap();
        registry.insert_source_fallback_path("P".to_string(), file);

        let start = UNIT_STAMP_OFFSET + 1000;
        let make = || {
            let ctx = TypeContext::new(Arc::new(IdGenerator::with_start_stamp(start)));
            let mut env = PersistentEnv::from_registry(&registry);
            env.set_nopervasives(true);
            (ctx, env)
        };
        let mut loaded = AHashMap::default();
        let segment = EnvUnits {
            make,
            loaded: &mut loaded,
            env: None,
            failed: None,
        }
        .segment("P")
        .expect("the unit is loaded and converted");

        let mut binders: Vec<(i32, &str)> = (segment.signature.identifiers.iter())
            .filter(|row| row.stamp > crate::types::predef::PREDEF_STAMP_BARRIER)
            .map(|row| (row.stamp, segment.text(row.name)))
            .collect();
        binders.sort_unstable();
        binders.dedup();
        let names = ["a", "b", "c", "d", "p", "q", "r", "s", "t"];
        let mut found: Vec<&str> = binders.iter().map(|binder| binder.1).collect();
        found.sort_unstable();
        assert!(names.iter().all(|name| found.contains(name)), "{binders:?}");
        assert!(binders.iter().all(|binder| binder.0 < UNIT_STAMP_OFFSET), "{binders:?}");
        assert!(binders.windows(2).all(|pair| pair[0].0 != pair[1].0), "{binders:?}");
    }
}
