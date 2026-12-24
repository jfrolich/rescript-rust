//! The new checker beside today's: the worker of a thread, and the units
//! today's checker knows as segments (CHECKER_REWRITE.md 10.19).

use super::from_old::published_segment;
use crate::cmi::persistent_env::PersistentEnv;
use crate::cmi::portable_types::serialize_pers_struct;
use crate::context::IdGenerator;
use crate::tc::Stop;
use crate::tc::scope::UnitSource;
use crate::tc::segment::Segment;
use crate::tc::unit::{Unit, Worker};
use crate::types::context::TypeContext;
use crate::types::thread_store::build_generation;
use std::cell::RefCell;
use std::sync::Arc;

thread_local! {
    /// The worker of this thread and the build it belongs to. A new build
    /// converts its units again, so the segments of the last one are let go
    /// with its worker. Read twice a unit, and only when the new checker is
    /// asked for.
    static WORKER: RefCell<Option<(u64, Box<Worker>)>> = const { RefCell::new(None) };
}

/// The units an environment finds. It and its context are the new checker's
/// own: nothing it reads is an import or a loaded unit of today's checker.
/// Both are made for the first unit read, so a unit that declines before has
/// neither.
struct EnvUnits<F> {
    make: F,
    env: Option<(TypeContext, PersistentEnv)>,
    /// The first unit that could not be converted.
    failed: Option<String>,
}

impl<F: Fn(&TypeContext) -> PersistentEnv> UnitSource for EnvUnits<F> {
    /// A unit an in-process build registered is its published form, converted
    /// once a build. Any other (a `.cmi`, a source) is loaded, and converted
    /// for the unit that asks.
    fn segment(&mut self, name: &str) -> Option<Arc<Segment>> {
        let (ctx, env) = self.env.get_or_insert_with(|| {
            let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
            let env = (self.make)(&ctx);
            (ctx, env)
        });
        let published = match env.published_unit(name) {
            Some(published) => published,
            None => {
                let loaded = env.find_pers_struct(name, ctx)?;
                Arc::new(serialize_pers_struct(&loaded, ctx, None))
            }
        };
        match published_segment(&published, ctx) {
            Ok(segment) => Some(segment),
            Err(error) => {
                self.failed.get_or_insert(error);
                None
            }
        }
    }
}

/// Check `unit` with the worker of this thread; `env` makes the environment
/// today's checker starts the unit with. The outer error is a unit that could not be
/// converted, which is a fault of the bridge and no answer.
/// `Worker::check_unit`, and one call of `env` for each unit named.
pub(crate) fn check_unit(
    unit: &Unit<'_>,
    env: impl Fn(&TypeContext) -> PersistentEnv,
) -> Result<Result<(), Stop>, String> {
    let generation = build_generation();
    // Taken out while it is used: a check that panics leaves no worker.
    let mut worker = match WORKER.take() {
        Some((of, worker)) if of == generation => worker,
        _ => Box::new(Worker::new()),
    };
    let mut units = EnvUnits {
        make: env,
        env: None,
        failed: None,
    };
    let answer = worker.check_unit(unit, &mut units).map(drop);
    WORKER.set(Some((generation, worker)));
    match units.failed {
        Some(error) => Err(error),
        None => Ok(answer),
    }
}
