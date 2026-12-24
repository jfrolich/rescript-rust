//! The modules a unit asked for: `Lam_compile_env.cached_tbl`
//! (compiler/core/lam_compile_env.ml:46-51).

use crate::cmi::persistent_env::{CmjExportArity, CmjExportConstant};
use crate::ident::Ident;
use crate::js_ir::{Kind, ModuleId};
use crate::name::Name;
use ahash::AHashMap;
use std::sync::Arc;

/// A table of exports as the resolver gave it, `None` until it is first read.
/// The resolver can read a file, so a module without the table is kept too.
type Read<T> = Option<Option<Arc<T>>>;

/// What the unit read of another module.
pub(crate) struct AskedModule {
    name: Name,
    /// The constants it exports.
    pub(crate) constants: Read<AHashMap<String, CmjExportConstant>>,
    /// The arities of its exports.
    pub(crate) arities: Read<AHashMap<String, CmjExportArity>>,
    /// The functions that may be inlined.
    pub(crate) lambdas: Read<crate::lambda::CmjExportLambdas>,
}

/// The modules in the order in which they were first asked for, and what was
/// read of them.
#[derive(Default)]
pub(crate) struct AskedModules {
    /// Another module where its exports are first asked for, by a pass of the
    /// optimizer too (`ask`), an external module where its first reference is
    /// compiled (`add_js_module`, lam_compile_env.ml:65-95), and the modules of
    /// dynamic imports. `populate_required_modules` imports them also when the
    /// program no longer reads them. The first entry of a module decides
    /// whether that import is static, as it does in OCaml:
    /// `Lam_module_ident.Cmp` does not compare `dynamic_import`, and a key of
    /// the table is not replaced.
    pub(crate) log: Vec<ModuleId>,
    modules: Vec<AskedModule>,
    /// Where each module is in `modules`.
    places: AHashMap<Name, u32>,
    /// The module asked for last.
    last: u32,
    #[cfg(test)]
    searches: usize,
}

impl AskedModules {
    /// `cmj_table_of_module_id ~dynamic_import:false` (lam_compile_env.ml:
    /// 91-100) for an ML module: the first time, `module` joins `log`. Cost:
    /// one comparison when `module` is the one asked for last, else `find`'s.
    #[inline]
    pub(crate) fn ask(&mut self, module: &Ident) -> &mut AskedModule {
        let name = module.name_atom();
        if self
            .modules
            .get(self.last as usize)
            .is_none_or(|last| last.name != name)
        {
            self.last = self.find(module, name);
        }
        &mut self.modules[self.last as usize]
    }

    /// Cost: one search by an interned name, whose hash is stored; the first
    /// time an insertion and two pushes.
    fn find(&mut self, module: &Ident, name: Name) -> u32 {
        #[cfg(test)]
        {
            self.searches += 1;
        }
        *self.places.entry(name).or_insert_with(|| {
            self.log.push(ModuleId {
                id: *module,
                kind: Kind::Ml,
                dynamic_import: false,
            });
            self.modules.push(AskedModule {
                name,
                constants: None,
                arities: None,
                lambdas: None,
            });
            self.modules.len() as u32 - 1
        })
    }

    /// Whether `ask` was called for the ML module `module`, which is then in
    /// `log`. Cost: one search by an interned name.
    pub(crate) fn has(&self, module: &Ident) -> bool {
        self.places.contains_key(&module.name_atom())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_module_asked_for_again_is_not_searched_and_is_logged_once() {
        let (a, b) = (Ident::create_persistent("A"), Ident::create_persistent("B"));
        for n in [1_000, 10_000] {
            let mut asked = AskedModules::default();
            for _ in 0..n {
                asked.ask(&a);
            }
            for _ in 0..n {
                asked.ask(&b).constants = Some(None);
            }
            assert_eq!(asked.searches, 2, "one search per run of one module");
            for _ in 0..n {
                assert!(asked.ask(&a).constants.is_none());
                assert!(asked.ask(&b).constants.is_some());
            }
            assert_eq!(asked.searches, 2 + 2 * n, "at most one search per question");
            let log: Vec<_> = asked.log.iter().map(|module| module.id.name()).collect();
            assert_eq!(log, ["A", "B"]);
        }
    }
}
