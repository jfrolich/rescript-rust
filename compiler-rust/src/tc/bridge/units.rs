//! The new checker beside today's: the worker of a thread, and the units
//! today's checker knows as segments (CHECKER_REWRITE.md 10.19).

use super::from_old::published_segment;
use crate::cmi::persistent_env::PersistentEnv;
use crate::cmi::portable_types::serialize_pers_struct;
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
        match published_segment(&published, ctx) {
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
    let answer = worker
        .check_unit(unit, &mut units)
        .map(|mut checked| read(&mut checked, deprecated.as_deref()));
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
