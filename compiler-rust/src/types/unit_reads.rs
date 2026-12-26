//! What a compiled module read of other units, from its typed tree: every
//! path rooted at a unit (values, constructors, labels, types, module types,
//! modules used as a whole), and every type the typed tree carries. Paired
//! with [`crate::cmi::item_deps::resolve_reads`], which closes these over the
//! declarations they reach.

use super::context::TypeContext;
use super::decl::{ConstructorDescription, ConstructorKind, LabelDescription};
use super::tast_iterator::{self as ti, TastIterator};
use super::type_expr::{SHARED_REF_BITS, SHARED_REF_TAG, STORE_REF_TAG, TypeDesc, TypeExprRef};
use super::typedtree::*;
use crate::cmi::item_deps::{Kind, ModuleUse, Segs, UnitRead, read_of_path};
use crate::name::Name;
use crate::types::path::Path;

/// Visited type nodes: one bitset per reference space (local arena,
/// per-thread store, shared store), indexed by node index.
#[derive(Default)]
struct SeenTypes {
    spaces: [Vec<u64>; 3],
}

impl SeenTypes {
    /// Mark `ty`; false when it was already marked.
    #[inline]
    fn insert(&mut self, ty: TypeExprRef) -> bool {
        let raw = ty.0;
        let (space, index) = if raw & STORE_REF_TAG == 0 {
            (0, raw)
        } else if raw & SHARED_REF_TAG == 0 {
            (1, raw & !SHARED_REF_BITS)
        } else {
            (2, raw & !SHARED_REF_BITS)
        };
        let index = index as usize;
        let bits = &mut self.spaces[space];
        let word = index / 64;
        if word >= bits.len() {
            bits.resize((word + 1).max(bits.len() * 2), 0);
        }
        let mask = 1u64 << (index % 64);
        let fresh = bits[word] & mask == 0;
        bits[word] |= mask;
        fresh
    }
}

struct Collector<'a> {
    ctx: &'a TypeContext,
    ta: &'a TypedArena,
    seen: SeenTypes,
    /// The walk stack of [`Collector::ty`], kept to reuse its buffer.
    stack: Vec<TypeExprRef>,
    /// The paths already read, by interned node, kind and use: a path's reads
    /// depend only on those, and many type nodes share a path.
    paths: ahash::AHashSet<(usize, Kind, ModuleUse)>,
    out: Vec<UnitRead>,
    /// Every path read, whatever its root, for the tests that compare two
    /// typed trees of one program.
    #[cfg(test)]
    trace: Vec<(String, Kind)>,
}

impl Collector<'_> {
    /// A path in the typed tree. A module is taken by it, whatever is done
    /// with it: only [`Collector::opened`] reads less.
    fn path(&mut self, path: &Path, kind: Kind) {
        self.used(path, kind, ModuleUse::Taken);
    }

    /// The module of an `open`: what is used of it has its own path.
    fn opened(&mut self, path: &Path) {
        self.used(path, Kind::Module, ModuleUse::Opened);
    }

    fn used(&mut self, path: &Path, kind: Kind, module_use: ModuleUse) {
        if self.paths.insert((path.node_addr(), kind, module_use)) {
            #[cfg(test)]
            self.trace.push((path.name(), kind));
            read_of_path(path, kind, module_use, None, &mut self.out);
        }
    }

    fn ty(&mut self, root: TypeExprRef) {
        let ctx = self.ctx;
        let mut stack = std::mem::take(&mut self.stack);
        stack.push(root);
        while let Some(ty) = stack.pop() {
            if !self.seen.insert(ty) {
                continue;
            }
            // The children are those `btype::iter_type_expr` visits; only a
            // variant goes through it, for its row walk.
            let desc = ctx.borrow_desc(ty);
            match &*desc {
                TypeDesc::Tconstr { path, args, .. } => {
                    self.path(path, Kind::Type);
                    stack.extend(ctx.type_list(args).iter());
                }
                TypeDesc::Tpackage { path, args, .. } => {
                    self.path(path, Kind::Modtype);
                    stack.extend(ctx.type_list(args).iter());
                }
                TypeDesc::Tarrow { args, ret } => {
                    stack.extend(ctx.type_args(args).iter().map(|arg| arg.typ));
                    stack.push(*ret);
                }
                TypeDesc::Ttuple(types) => stack.extend(ctx.type_list(types).iter()),
                TypeDesc::Tobject { fields } => stack.push(*fields),
                TypeDesc::Tfield { typ, rest, .. } => {
                    stack.push(*typ);
                    stack.push(*rest);
                }
                TypeDesc::Tlink(t) | TypeDesc::Tsubst(t) => stack.push(*t),
                TypeDesc::Tpoly { body, vars } => {
                    stack.push(*body);
                    stack.extend(ctx.type_list(vars).iter());
                }
                TypeDesc::Tvar(..) | TypeDesc::Tunivar(..) | TypeDesc::Tnil => {}
                TypeDesc::Tvariant(row) => {
                    let row = &ctx.row_desc(row);
                    if let Some((path, _)) = &row.row_name {
                        self.path(path, Kind::Type);
                    }
                    super::btype::iter_type_expr(ctx, ty, |child| stack.push(child));
                }
            }
        }
        self.stack = stack;
    }

    fn constructor(&mut self, cd: &ConstructorDescription) {
        if let ConstructorKind::Extension(path) = &cd.cstr_kind {
            self.path(path, Kind::Extension);
        }
        self.ty(cd.cstr_res);
        for arg in &cd.cstr_args {
            self.ty(*arg);
        }
    }

    fn label(&mut self, ld: &LabelDescription) {
        self.ty(ld.lbl_res);
        self.ty(ld.lbl_arg);
    }
}

impl Collector<'_> {
    /// The reads of a discharged derived item: the path each obligation
    /// resolved to, and the types of its value instances and bindings. Its
    /// general form reads the same: every identifier of it is an obligation,
    /// and the type of each of its expressions and patterns is a part of an
    /// obligation's instance.
    /// Cost: O(obligations + bindings of the item) paths, and each type node
    /// they reach once per unit.
    fn derived(&mut self, idx: crate::binary_ast::derive::plan::DerivedIdx) {
        use crate::types::derived::Resolved;
        let table = &self.ta.derived;
        for resolved in table.resolved_of(idx) {
            match resolved {
                Resolved::Value { path, instance } => {
                    self.path(&path, Kind::Value);
                    self.ty(instance);
                }
                Resolved::Type(path) => self.path(&path, Kind::Type),
                Resolved::Equation | Resolved::Label(_) | Resolved::Constructor { .. } | Resolved::Literal(_) => {}
            }
        }
        for bound in table.bound(idx) {
            self.ty(bound.ty);
        }
    }
}

impl<'a> TastIterator<'a> for Collector<'a> {
    fn arena(&self) -> &'a TypedArena {
        self.ta
    }

    fn expr(&mut self, e: &Expression) {
        for (extra, _, _) in self.ta.exp_extra(e).iter() {
            match extra {
                ExpExtra::Texp_open(_, path, _, _) => self.opened(path),
                ExpExtra::Texp_constraint(_)
                | ExpExtra::Texp_coerce { .. }
                | ExpExtra::Texp_newtype(_) => {}
            }
        }
        match &e.exp_desc {
            ExpressionDesc::Texp_ident(path, _, _) => self.path(path, Kind::Value),
            ExpressionDesc::Texp_construct(_, cd, _) => self.constructor(cd),
            ExpressionDesc::Texp_field(_, _, ld) | ExpressionDesc::Texp_setfield(_, _, ld, _) => {
                self.label(ld)
            }
            ExpressionDesc::Texp_record { fields, .. } => {
                for (ld, _, _) in self.ta.record_fields(*fields) {
                    self.label(ld);
                }
            }
            _ => {}
        }
        self.ty(e.exp_type);
        ti::walk_expr(self, e);
    }

    fn pat(&mut self, p: &Pattern) {
        for (extra, _, _) in self.ta.pat_extra(p).iter() {
            if let PatExtra::Tpat_type(path, _) = extra {
                self.path(path, Kind::Type);
            }
        }
        match &p.pat_desc {
            PatternDesc::Tpat_construct(_, cd, _) => self.constructor(cd),
            PatternDesc::Tpat_record(fields, _, rest) => {
                for (_, ld, _, _) in fields {
                    self.label(ld);
                }
                if let Some(rest) = rest {
                    self.ty(rest.rest_type);
                }
            }
            _ => {}
        }
        self.ty(p.pat_type);
        ti::walk_pat(self, p);
    }

    fn typ(&mut self, t: &TypedCoreType) {
        match &t.ctyp_desc {
            TypedCoreTypeDesc::Ttyp_constr(path, _, _) => self.path(path, Kind::Type),
            TypedCoreTypeDesc::Ttyp_package(pack) => self.path(&pack.pack_path, Kind::Modtype),
            _ => {}
        }
        self.ty(t.ctyp_type);
        ti::walk_typ(self, t);
    }

    fn module_expr(&mut self, m: &ModuleExpr) {
        match &m.mod_desc {
            ModuleExprDesc::Tmod_ident(path, _) => self.path(path, Kind::Module),
            ModuleExprDesc::Tmod_structure(_)
            | ModuleExprDesc::Tmod_apply(..)
            | ModuleExprDesc::Tmod_functor(..)
            | ModuleExprDesc::Tmod_constraint(..)
            | ModuleExprDesc::Tmod_unpack(..) => {}
        }
        ti::walk_module_expr(self, m);
    }

    fn module_type(&mut self, m: &ModuleType) {
        match &m.mty_desc {
            ModuleTypeDesc::Tmty_ident(path, _) => self.path(path, Kind::Modtype),
            ModuleTypeDesc::Tmty_alias(path, _) => self.path(path, Kind::Module),
            ModuleTypeDesc::Tmty_with(_, constraints) => {
                for (_, _, constraint) in constraints {
                    match constraint {
                        WithConstraint::Twith_module(path, _)
                        | WithConstraint::Twith_modsubst(path, _) => self.path(path, Kind::Module),
                        WithConstraint::Twith_type(_) | WithConstraint::Twith_typesubst(_) => {}
                    }
                }
            }
            ModuleTypeDesc::Tmty_signature(_)
            | ModuleTypeDesc::Tmty_functor(..)
            | ModuleTypeDesc::Tmty_typeof(_) => {}
        }
        ti::walk_module_type(self, m);
    }

    fn structure_item(&mut self, item: &StructureItem) {
        match &item.str_desc {
            StructureItemDesc::Tstr_open(od) => self.opened(&od.open_path),
            StructureItemDesc::Tstr_typext(te) => self.path(&te.tyext_path, Kind::Type),
            StructureItemDesc::Tstr_derived(idx) => self.derived(*idx),
            StructureItemDesc::Tstr_eval(..)
            | StructureItemDesc::Tstr_value(..)
            | StructureItemDesc::Tstr_primitive(_)
            | StructureItemDesc::Tstr_type(..)
            | StructureItemDesc::Tstr_exception(_)
            | StructureItemDesc::Tstr_module(_)
            | StructureItemDesc::Tstr_recmodule(_)
            | StructureItemDesc::Tstr_modtype(_)
            | StructureItemDesc::Tstr_include(_)
            | StructureItemDesc::Tstr_attribute(_) => {}
        }
        ti::walk_structure_item(self, item);
    }

    fn signature_item(&mut self, item: &TypedSignatureItem) {
        match &item.sig_desc {
            TypedSignatureItemDesc::Tsig_open(od) => self.opened(&od.open_path),
            TypedSignatureItemDesc::Tsig_typext(te) => self.path(&te.tyext_path, Kind::Type),
            TypedSignatureItemDesc::Tsig_value(_)
            | TypedSignatureItemDesc::Tsig_type(..)
            | TypedSignatureItemDesc::Tsig_exception(_)
            | TypedSignatureItemDesc::Tsig_module(_)
            | TypedSignatureItemDesc::Tsig_recmodule(_)
            | TypedSignatureItemDesc::Tsig_modtype(_)
            | TypedSignatureItemDesc::Tsig_include(_)
            | TypedSignatureItemDesc::Tsig_attribute(_) => {}
        }
        ti::walk_signature_item(self, item);
    }

    fn extension_constructor(&mut self, ext: &ExtensionConstructor) {
        if let ExtensionConstructorKind::Text_rebind(path, _) = &ext.ext_kind {
            self.path(path, Kind::Extension);
        }
        ti::walk_extension_constructor(self, ext);
    }
}

/// The modules `opens` names, each a unit or a path into one.
/// Cost: one step per segment.
fn opened(opens: &[String]) -> impl Iterator<Item = UnitRead> + '_ {
    opens.iter().map(|path| {
        let mut segs = path.split('.').map(Name::new);
        UnitRead {
            unit: segs.next().expect("a string splits into one part at least"),
            segs: segs.collect::<Segs>(),
            kind: Kind::Module,
            module_use: ModuleUse::Opened,
        }
    })
}

/// The reads of an implementation; `opens` are the modules opened by the
/// command line and by the file's own `@@config`.
pub fn structure_reads(
    ctx: &TypeContext,
    ta: &TypedArena,
    structure: &Structure,
    opens: &[String],
) -> Vec<UnitRead> {
    let mut collector = Collector {
        ctx,
        ta,
        seen: SeenTypes::default(),
        stack: Vec::new(),
        paths: ahash::AHashSet::new(),
        out: opened(opens).collect(),
        #[cfg(test)]
        trace: Vec::new(),
    };
    collector.structure(structure);
    collector.out
}

/// The reads of an interface.
pub fn signature_reads(
    ctx: &TypeContext,
    ta: &TypedArena,
    signature: &TypedSignature,
    opens: &[String],
) -> Vec<UnitRead> {
    let mut collector = Collector {
        ctx,
        ta,
        seen: SeenTypes::default(),
        stack: Vec::new(),
        paths: ahash::AHashSet::new(),
        out: opened(opens).collect(),
        #[cfg(test)]
        trace: Vec::new(),
    };
    collector.signature(signature);
    collector.out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_ast::derive::fixtures::{DECLARATIONS, derive_source};
    use crate::types::derived::tests::type_context;
    use crate::types::typecore::TypeCheckContext;
    use crate::types::{initial_env, typemod};
    use std::collections::BTreeSet;

    /// The paths a program's typed tree reads, with their kinds, and whether
    /// a derived item of it was discharged from a plan.
    fn paths_read(source: &str, plans: bool) -> (BTreeSet<(String, String)>, bool) {
        let (parser, structure) = derive_source(source, plans);
        let arena = parser.arena();
        let type_ctx = type_context();
        let mut tctx = TypeCheckContext::new(&type_ctx, arena);
        let env = initial_env(&type_ctx);
        let (typed, _) = typemod::type_structure(&mut tctx, &env, arena, &structure).unwrap();
        let planned = tctx.typed.derived.discharged() > 0;
        let mut collector = Collector {
            ctx: &type_ctx,
            ta: &tctx.typed,
            seen: SeenTypes::default(),
            stack: Vec::new(),
            paths: ahash::AHashSet::new(),
            out: Vec::new(),
            trace: Vec::new(),
        };
        collector.structure(&typed);
        let paths = collector
            .trace
            .into_iter()
            .map(|(path, kind)| (path, format!("{kind:?}")))
            .collect();
        (paths, planned)
    }

    /// `-open Mid.K` opens a module of the unit `Mid`.
    #[test]
    fn an_opened_path_reads_the_unit_it_starts_at() {
        let opens = ["Low", "Mid.K.N"].map(String::from);
        let reads: Vec<UnitRead> = opened(&opens).collect();
        let expected = [("Low", vec![]), ("Mid", vec!["K", "N"])].map(|(unit, segs)| UnitRead {
            unit: Name::new(unit),
            segs: segs.into_iter().map(Name::new).collect(),
            kind: Kind::Module,
            module_use: ModuleUse::Opened,
        });
        assert_eq!(reads, expected);
    }

    /// A discharged item reads the paths its general form reads.
    #[test]
    fn a_discharged_item_reads_what_its_general_form_reads() {
        let nested = crate::binary_ast::derive::fixtures::NESTED.map(|(source, _)| source);
        for source in DECLARATIONS.into_iter().chain(nested) {
            let (planned, discharged) = paths_read(source, true);
            let (mut general, none) = paths_read(source, false);
            assert!(discharged && !none);
            // The general form names its own parameter, a local: no read of
            // a unit, and a plan has no identifier for it.
            assert!(general.remove(&("v".to_string(), "Value".to_string())));
            assert!(
                planned.iter().any(|(_, kind)| kind == "Value"),
                "{planned:?}"
            );
            assert_eq!(planned, general, "{source}");
        }
    }
}
