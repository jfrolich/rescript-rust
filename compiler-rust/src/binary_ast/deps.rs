//! Module dependency extraction from AST
//!
//! This module provides functionality to extract module dependencies from
//! ReScript AST, matching the OCaml implementation in `compiler/frontend/ast_extract.ml`.
//!
//! Dependencies are extracted by walking the AST and collecting all module references
//! from Longidents. Only uppercase module names are collected (lowercase names are
//! local bindings, not module references).

use std::collections::BTreeSet;

use crate::fast_hash::{AHashMap, AHashSet};
use crate::intern::StrIdx;
use crate::parse_arena::{
    CoreTypeIdx, ExprIdx, LidentIdx, ModExprIdx, ModTypeIdx, ParseArena, PatIdx,
};
use crate::parser::ast::PexpApply;
use crate::parser::ast::{
    Case, ConstructorArguments, CoreType, CoreTypeDesc, Expression, ExpressionDesc, Extension,
    ExtensionConstructor, ExtensionConstructorKind, LabelDeclaration, ModuleExpr, ModuleExprDesc,
    ModuleType, ModuleTypeDeclaration, ModuleTypeDesc, ObjectField, Pattern, PatternDesc, RecFlag,
    RowField, SignatureItem, SignatureItemDesc, StructureItem, StructureItemDesc, TypeDeclaration,
    TypeExtension, TypeKind, ValueBinding, ValueDescription, WithConstraint,
};
use crate::parser::longident::Longident;

/// A set of module dependencies, sorted for deterministic output.
pub type Dependencies = BTreeSet<String>;

/// Extract module dependencies from a structure (implementation).
///
/// The modules the file opens by its own `@@config({flags: ["-open", ...]})`
/// count as well, as the paths written there: `Ast_extract` adds
/// `Clflags.open_modules`, which by then holds the file's own flags
/// (compiler/depends/ast_extract.ml:43-47).
///
/// Cost: O(nodes) of the tree; the attribute is looked for only among the
/// leading attributes, stopping at the first other item.
pub fn extract_structure_deps<'a>(
    arena: &'a ParseArena,
    structure: &'a [StructureItem],
) -> Dependencies {
    let mut collector = DependencyCollector::new(arena);
    collector.add_structure(structure);
    let mut deps = collector.finish();
    deps.extend(crate::driver::extract_file_config_from_structure(structure, arena).open_modules);
    deps
}

/// The `[%error]` extension OCaml `Depend` raises on while extracting the
/// dependencies of a structure (depend.ml:92-96), if any.
pub fn structure_error_extension<'a>(
    arena: &'a ParseArena,
    structure: &'a [StructureItem],
) -> Option<Extension> {
    let mut collector = DependencyCollector::new(arena);
    collector.add_structure(structure);
    collector.error_extension
}

/// The `[%error]` extension OCaml `Depend` raises on for a signature.
pub fn signature_error_extension<'a>(
    arena: &'a ParseArena,
    signature: &'a [SignatureItem],
) -> Option<Extension> {
    let mut collector = DependencyCollector::new(arena);
    collector.add_signature(signature);
    collector.error_extension
}

/// Extract module dependencies from a signature (interface).
/// Its own `-open` flags count as in [`extract_structure_deps`].
///
/// Cost: that of [`extract_structure_deps`].
pub fn extract_signature_deps<'a>(
    arena: &'a ParseArena,
    signature: &'a [SignatureItem],
) -> Dependencies {
    let mut collector = DependencyCollector::new(arena);
    collector.add_signature(signature);
    let mut deps = collector.finish();
    deps.extend(crate::driver::extract_file_config_from_signature(signature, arena).open_modules);
    deps
}

/// The modules in a module: a run of `DependencyCollector::members`. Empty too
/// when they are not known, as those of a functor's result: a name that an
/// `open` of such a module may bring is taken for a unit, as OCaml does.
#[derive(Debug, Clone, Copy, Default)]
struct Members {
    start: u32,
    end: u32,
}

/// A module name in scope.
struct Binding<'a> {
    name: &'a str,
    members: Members,
    /// Whether the name is one of the module around it. An `open` and a pattern
    /// bring names into scope that are not.
    member: bool,
    /// The binding of the same name around this one.
    outer: Option<u32>,
}

/// Collector for module dependencies.
struct DependencyCollector<'a> {
    arena: &'a ParseArena,
    deps: BTreeSet<String>,
    /// The local modules in scope, innermost last: `bv` in depend.ml. A name in
    /// it is no dependency. A scope is left with [`Self::leave`], which puts
    /// back what its names hid.
    scope: Vec<Binding<'a>>,
    /// The innermost binding of each name in `scope`.
    innermost: AHashMap<&'a str, u32>,
    /// See [`Members`].
    members: Vec<(&'a str, Members)>,
    /// The names met in the scope that is closed; empty between calls.
    seen: AHashSet<&'a str>,
    /// The first `[%error]`/`[%ocaml.error]` extension reached; OCaml
    /// `Depend.handle_extension` (depend.ml:92-96) raises there.
    error_extension: Option<Extension>,
}

impl<'a> DependencyCollector<'a> {
    fn new(arena: &'a ParseArena) -> Self {
        Self {
            arena,
            deps: BTreeSet::new(),
            scope: Vec::new(),
            innermost: AHashMap::new(),
            members: Vec::new(),
            seen: AHashSet::new(),
            error_extension: None,
        }
    }

    /// OCaml `Depend.handle_extension` (depend.ml:92-96).
    fn handle_extension(&mut self, ext: &Extension) {
        if self.error_extension.is_none() && self.arena.get_string(ext.0.txt) == "error" {
            self.error_extension = Some(ext.clone());
        }
    }

    /// Bring the module `name` into scope. O(1).
    fn bind(&mut self, name: &'a str, members: Members, member: bool) {
        let at = self.scope.len() as u32;
        let outer = self.innermost.insert(name, at);
        self.scope.push(Binding {
            name,
            members,
            member,
            outer,
        });
    }

    /// Bring the modules in a module into scope, for an `open` or, with
    /// `member`, an `include`. O(their number).
    fn bind_all(&mut self, members: Members, member: bool) {
        for at in members.start..members.end {
            let (name, inner) = self.members[at as usize];
            self.bind(name, inner, member);
        }
    }

    /// Leave the scope that began when `scope` had the length `start`.
    /// O(1) per name bound in it.
    fn leave(&mut self, start: usize) {
        while self.scope.len() > start {
            let Binding { name, outer, .. } = self.scope.pop().expect("longer than its start");
            match outer {
                Some(outer) => self.innermost.insert(name, outer),
                None => self.innermost.remove(name),
            };
        }
    }

    /// Leave a structure or a signature and give the modules in it, of each
    /// name the last. O(1) per name bound in it.
    fn close(&mut self, start: usize) -> Members {
        let first = self.members.len();
        for binding in self.scope[start..].iter().rev() {
            if binding.member && self.seen.insert(binding.name) {
                self.members.push((binding.name, binding.members));
            }
        }
        self.seen.clear();
        self.leave(start);
        Members {
            start: first as u32,
            end: self.members.len() as u32,
        }
    }

    /// The modules in the module `lid` when it is a local one (`lookup_map`,
    /// depend.ml:58-62). Cost: one step per module in each module of the path.
    fn local_module(&self, lid: &Longident) -> Option<Members> {
        match lid {
            Longident::Lident(name) => {
                let at = *self.innermost.get(self.arena.get_string(*name))?;
                Some(self.scope[at as usize].members)
            }
            Longident::Ldot(parent, name) => {
                let Members { start, end } = self.local_module(parent)?;
                let name = self.arena.get_string(*name);
                let mut members = self.members[start as usize..end as usize].iter();
                members
                    .find(|(member, _)| *member == name)
                    .map(|(_, members)| *members)
            }
            Longident::Lapply(..) => None,
        }
    }

    /// Finish collecting and return the filtered dependencies.
    fn finish(self) -> Dependencies {
        // Filter out:
        // - Empty strings
        // - Strings starting with '*' (like *predef*)
        self.deps
            .into_iter()
            .filter(|s| !s.is_empty() && !s.starts_with('*'))
            .collect()
    }

    // ========== Arena index helper methods ==========

    fn add_expr_idx(&mut self, idx: ExprIdx) {
        let arena = self.arena;
        let expr = arena.get_expr(arena.expanded(idx));
        self.add_expression(expr);
    }

    fn add_pat_idx(&mut self, idx: PatIdx, unpacked: &mut Vec<&'a str>) {
        self.add_pattern(self.arena.get_pat(idx), unpacked);
    }

    /// Visit a pattern and bring the modules it unpacks into scope.
    fn bind_pattern(&mut self, idx: PatIdx) {
        let mut unpacked = Vec::new();
        self.add_pat_idx(idx, &mut unpacked);
        for name in unpacked {
            self.bind(name, Members::default(), false);
        }
    }

    /// Visit the bindings of a `let` and bring the modules their patterns
    /// unpack into scope: for the values too only when it is recursive
    /// (`add_bindings`, depend.ml:352-356). A type in a pattern never means a
    /// module that another pattern of the group unpacks, so all patterns come
    /// first; OCaml binds after each and misses the unit.
    fn add_bindings(&mut self, recursive: bool, bindings: &'a [ValueBinding]) {
        let mut unpacked = Vec::new();
        for binding in bindings {
            self.add_pat_idx(binding.pvb_pat, &mut unpacked);
        }
        let start = self.scope.len();
        if recursive {
            for name in &unpacked {
                self.bind(name, Members::default(), false);
            }
        }
        for binding in bindings {
            self.add_expr_idx(binding.pvb_expr);
        }
        if !recursive {
            debug_assert_eq!(self.scope.len(), start, "an expression leaves its scopes");
            for name in unpacked {
                self.bind(name, Members::default(), false);
            }
        }
    }

    fn add_core_type_idx(&mut self, idx: CoreTypeIdx) {
        let arena = self.arena;
        let ty = arena.get_core_type(idx);
        self.add_core_type(ty);
    }

    fn add_mod_expr_idx(&mut self, idx: ModExprIdx) -> Members {
        let arena = self.arena;
        let me = arena.get_mod_expr(idx);
        self.add_module_expr(me)
    }

    fn add_mod_type_idx(&mut self, idx: ModTypeIdx) -> Members {
        let arena = self.arena;
        let mt = arena.get_mod_type(idx);
        self.add_module_type(mt)
    }

    // ========== Longident methods ==========

    /// Add a module reference from a Longident (full path).
    /// This is used for module-level references like `open Foo` or `include Bar`.
    fn add_longident_full(&mut self, lid: &Longident) {
        // Get the root module name (the head of `Longident.flatten`, where an
        // application contributes its functor path).
        // `second` is the component right after the head when the path is a
        // plain dotted path (depend.ml `add_path`'s `m :: _`).
        let mut head = lid;
        let mut second = None;
        let first = loop {
            match head {
                Longident::Lident(s) => break *s,
                Longident::Ldot(prefix, s) => {
                    second = Some(*s);
                    head = prefix;
                }
                Longident::Lapply(prefix, _) => {
                    second = None;
                    head = prefix;
                }
            }
        };
        {
            // Look up the string content
            let first_str = self.arena.get_string(first);
            // Only add if it starts with uppercase (module reference)
            // Lowercase identifiers are local bindings
            // Also skip if it's a bound module name in scope
            if first_str
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase())
                && !self.innermost.contains_key(first_str)
            {
                if !self.deps.contains(first_str) {
                    self.deps.insert(first_str.to_string());
                }
                // depend.ml `add_path`: also record `S.M` for a qualified free
                // path, so a build system can resolve `M` when `S` is the
                // module's own namespace.
                if let Some(second) = second {
                    let qualified = format!("{}.{}", first_str, self.arena.get_string(second));
                    if !self.deps.contains(&qualified) {
                        self.deps.insert(qualified);
                    }
                }
            }
        }

        // Also collect from functor applications
        if let Longident::Lapply(func, arg) = lid {
            self.add_longident_full(func);
            self.add_longident_full(arg);
        }
    }

    /// Add a module reference from a Longident, but only the parent module.
    /// This matches OCaml's `add_parent` function: for `Foo.bar` it adds `Foo`,
    /// but for `bar` alone it adds nothing.
    ///
    /// This is used for value/type/constructor references where a simple Lident
    /// like `None` or `Some` refers to a local constructor, not a module dependency.
    fn add_longident_parent(&mut self, lid: &Longident) {
        match lid {
            Longident::Ldot(parent, _) => {
                // For dotted paths like Foo.bar, add the parent path
                self.add_longident_full(parent);
            }
            Longident::Lapply(func, arg) => {
                // For functor applications, add both parts
                self.add_longident_full(func);
                self.add_longident_full(arg);
            }
            Longident::Lident(_) => {
                // For simple identifiers like `None` or `foo`, don't add anything
                // These are local values/constructors, not module references
            }
        }
    }

    /// Add a module reference from a LidentIdx (arena-allocated longident).
    /// Uses add_parent semantics - only parent modules, not simple identifiers.
    fn add_lident_idx(&mut self, lid_idx: LidentIdx) {
        let lid = self.arena.get_longident(lid_idx);
        self.add_longident_parent(lid);
    }

    /// Add a full module path reference from a LidentIdx.
    /// Used for module-level references like `open Foo`, `include Bar`, or module idents.
    fn add_lident_idx_full(&mut self, lid_idx: LidentIdx) {
        let lid = self.arena.get_longident(lid_idx);
        self.add_longident_full(lid);
    }

    /// Visit a reference to the module `lid` and give the modules in it.
    fn add_module_path(&mut self, lid: LidentIdx) -> Members {
        self.add_lident_idx_full(lid);
        self.local_module(self.arena.get_longident(lid))
            .unwrap_or_default()
    }

    /// `open_module` (depend.ml:80-87).
    fn open_module(&mut self, lid: LidentIdx) {
        let members = self.add_module_path(lid);
        self.bind_all(members, false);
    }

    // ========== Structure ==========

    fn add_structure(&mut self, structure: &'a [StructureItem]) {
        for item in structure {
            self.add_structure_item(item);
        }
    }

    fn add_structure_item(&mut self, item: &'a StructureItem) {
        match &item.pstr_desc {
            // The modules a plan refers to are those of its free names.
            StructureItemDesc::Pstr_derived(idx) => {
                for name in crate::binary_ast::derive::free_names(self.arena, *idx) {
                    self.add_lident_idx(name);
                }
            }
            StructureItemDesc::Pstr_eval(inner) => {
                let (ref expr, ref _attrs) = **inner;
                self.add_expr_idx(*expr);
            }
            StructureItemDesc::Pstr_value(inner) => {
                let (rec_flag, bindings) = *inner;
                self.add_bindings(rec_flag == RecFlag::Recursive, self.arena.vb_list(bindings));
            }
            StructureItemDesc::Pstr_primitive(vd) => {
                self.add_value_description(vd);
            }
            StructureItemDesc::Pstr_type(inner) => {
                let (ref _rec_flag, ref decls) = **inner;
                for decl in decls {
                    self.add_type_declaration(decl);
                }
            }
            StructureItemDesc::Pstr_typext(ext) => {
                self.add_type_extension(ext);
            }
            StructureItemDesc::Pstr_exception(ext_ctor) => {
                self.add_extension_constructor(ext_ctor);
            }
            StructureItemDesc::Pstr_module(mb) => {
                let members = self.add_mod_expr_idx(mb.pmb_expr);
                self.bind(self.arena.get_string(mb.pmb_name.txt), members, true);
            }
            StructureItemDesc::Pstr_recmodule(mbs) => {
                self.add_recursive_modules(mbs.iter().map(|mb| mb.pmb_name.txt), |this, at| {
                    this.add_mod_expr_idx(mbs[at].pmb_expr)
                });
            }
            StructureItemDesc::Pstr_modtype(mtd) => {
                self.add_module_type_declaration(mtd);
            }
            StructureItemDesc::Pstr_open(od) => {
                self.open_module(od.popen_lid.txt);
            }
            StructureItemDesc::Pstr_include(incl) => {
                let members = self.add_mod_expr_idx(incl.pincl_mod);
                self.bind_all(members, true);
            }
            StructureItemDesc::Pstr_attribute(_) | StructureItemDesc::Pstr_raw(_) => {
                // Attributes and raw JavaScript don't contribute dependencies
            }
            StructureItemDesc::Pstr_extension(inner) => {
                self.handle_extension(&inner.0);
            }
        }
    }

    /// Visit recursive modules with all their names in scope, and then say what
    /// is in each. OCaml leaves that open (depend.ml:512-519).
    fn add_recursive_modules(
        &mut self,
        names: impl Iterator<Item = StrIdx> + Clone,
        mut visit: impl FnMut(&mut Self, usize) -> Members,
    ) {
        for name in names.clone() {
            self.bind(self.arena.get_string(name), Members::default(), true);
        }
        let visited: Vec<_> = names
            .enumerate()
            .map(|(at, name)| (name, visit(self, at)))
            .collect();
        for (name, members) in visited {
            self.bind(self.arena.get_string(name), members, true);
        }
    }

    // ========== Signature ==========

    fn add_signature(&mut self, signature: &'a [SignatureItem]) {
        for item in signature {
            self.add_signature_item(item);
        }
    }

    fn add_signature_item(&mut self, item: &'a SignatureItem) {
        match &item.psig_desc {
            SignatureItemDesc::Psig_value(vd) => {
                self.add_value_description(vd);
            }
            SignatureItemDesc::Psig_type(inner) => {
                let (ref _rec_flag, ref decls) = **inner;
                for decl in decls {
                    self.add_type_declaration(decl);
                }
            }
            SignatureItemDesc::Psig_typext(ext) => {
                self.add_type_extension(ext);
            }
            SignatureItemDesc::Psig_exception(ext_ctor) => {
                self.add_extension_constructor(ext_ctor);
            }
            SignatureItemDesc::Psig_module(md) => {
                let members = self.add_mod_type_idx(md.pmd_type);
                self.bind(self.arena.get_string(md.pmd_name.txt), members, true);
            }
            SignatureItemDesc::Psig_recmodule(mds) => {
                self.add_recursive_modules(mds.iter().map(|md| md.pmd_name.txt), |this, at| {
                    this.add_mod_type_idx(mds[at].pmd_type)
                });
            }
            SignatureItemDesc::Psig_modtype(mtd) => {
                self.add_module_type_declaration(mtd);
            }
            SignatureItemDesc::Psig_open(od) => {
                self.open_module(od.popen_lid.txt);
            }
            SignatureItemDesc::Psig_include(incl) => {
                let members = self.add_mod_type_idx(incl.pincl_mod);
                self.bind_all(members, true);
            }
            SignatureItemDesc::Psig_attribute(_attr) => {
                // Attributes don't contribute dependencies
            }
            SignatureItemDesc::Psig_extension(inner) => {
                self.handle_extension(&inner.0);
            }
        }
    }

    // ========== Expressions ==========

    fn add_expression(&mut self, expr: &'a Expression) {
        match &expr.pexp_desc {
            ExpressionDesc::Pexp_ident(lid) => {
                self.add_lident_idx(lid.txt);
            }
            ExpressionDesc::Pexp_braces(braces) => self.add_expr_idx(braces.expr),
            ExpressionDesc::Pexp_constant(_) | ExpressionDesc::Pexp_regexp(_) => {}
            ExpressionDesc::Pexp_ternary(inner) => {
                let (cond, consequent, alternate) = **inner;
                self.add_expr_idx(cond);
                self.add_expr_idx(consequent);
                self.add_expr_idx(alternate);
            }
            ExpressionDesc::Pexp_break | ExpressionDesc::Pexp_continue => {}
            ExpressionDesc::Pexp_let(inner) => {
                let (rec_flag, bindings, body) = *inner;
                let start = self.scope.len();
                self.add_bindings(rec_flag == RecFlag::Recursive, self.arena.vb_list(bindings));
                self.add_expr_idx(body);
                self.leave(start);
            }
            ExpressionDesc::Pexp_fun(inner) => {
                // OCaml Depend.add_expr folds over all n-ary parameters
                // (compiler/ml/depend.ml:215-226): for each parameter visit its
                // default expression then its pattern, threading bound module
                // names through the parameter list, before visiting the body.
                // The parser-facing parameter list lives in a sparse side table;
                // only the first parameter is kept in the compact node payload.
                let arena = self.arena;
                let nary_params: &'a [crate::parser::ast::FunParam] =
                    arena.stored_nary_fun_params(inner).unwrap_or(&[]);
                let start = self.scope.len();
                let first = [(inner.default, inner.lhs)];
                let mut parameter = |default: Option<ExprIdx>, pattern| {
                    if let Some(default) = default {
                        self.add_expr_idx(default);
                    }
                    self.bind_pattern(pattern);
                };
                if nary_params.is_empty() {
                    first
                        .into_iter()
                        .for_each(|(default, pattern)| parameter(default, pattern));
                } else {
                    nary_params
                        .iter()
                        .for_each(|param| parameter(param.p_default, param.p_pat));
                }
                if inner.is_async {
                    self.add_lident_idx(arena.promise_async_lident());
                }
                self.add_expr_idx(inner.rhs);
                self.leave(start);
            }
            ExpressionDesc::Pexp_apply(inner) => {
                let PexpApply { funct, args, .. } = *inner;
                self.add_expr_idx(funct);
                for (_label, arg) in self.arena.apply_args(args) {
                    self.add_expr_idx(*arg);
                }
            }
            ExpressionDesc::Pexp_template(template) => {
                for value in &template.values {
                    self.add_expr_idx(*value);
                }
            }
            ExpressionDesc::Pexp_tagged_template(template) => {
                self.add_expr_idx(template.tag);
                for value in &template.values {
                    self.add_expr_idx(*value);
                }
            }
            ExpressionDesc::Pexp_match((expr, cases)) => {
                self.add_expr_idx(*expr);
                for case in self.arena.case_list(*cases) {
                    self.add_case(case);
                }
            }
            // depend.ml: `add_expr bv e; add_cases bv pel; add_opt add_expr bv finally`.
            ExpressionDesc::Pexp_try((expr, cases, finally)) => {
                self.add_expr_idx(*expr);
                for case in self.arena.case_list(*cases) {
                    self.add_case(case);
                }
                if let Some(finally) = finally {
                    self.add_expr_idx(*finally);
                }
            }
            ExpressionDesc::Pexp_tuple(exprs) | ExpressionDesc::Pexp_array(exprs) => {
                for expr in self.arena.expr_list(*exprs) {
                    self.add_expr_idx(*expr);
                }
            }
            ExpressionDesc::Pexp_dict(entries) => {
                for entry in &**entries {
                    match entry {
                        crate::parser::ast::DictEntry::Pdict_entry(_, e)
                        | crate::parser::ast::DictEntry::Pdict_spread(e) => self.add_expr_idx(*e),
                    }
                }
            }
            // compiler/ml/depend.ml Pexp_spread.
            ExpressionDesc::Pexp_spread(_, elements) => {
                for element in self.arena.spread_element_list(*elements) {
                    self.add_expr_idx(element.expr());
                }
            }
            ExpressionDesc::Pexp_construct(lid, args) => {
                self.add_lident_idx(lid.txt);
                for arg in self.arena.expr_list(args.txt) {
                    self.add_expr_idx(*arg);
                }
            }
            ExpressionDesc::Pexp_variant(inner) => {
                for arg in self.arena.expr_list(inner.1.txt) {
                    self.add_expr_idx(*arg);
                }
            }
            ExpressionDesc::Pexp_record(inner) => {
                let (ref fields, ref spread) = *inner;
                for field in self.arena.expr_field_list(*fields) {
                    self.add_lident_idx(field.lid.txt);
                    self.add_expr_idx(field.expr);
                }
                if let Some(spread) = spread {
                    // spread is ExprIdx
                    let spread = *spread;
                    self.add_expr_idx(spread);
                }
            }
            ExpressionDesc::Pexp_field(expr, lid) => {
                // expr is ExprIdx
                let expr = *expr;
                self.add_expr_idx(expr);
                self.add_lident_idx(lid.txt);
            }
            ExpressionDesc::Pexp_setfield(inner) => {
                let (ref expr1, ref lid, ref expr2) = **inner;
                // expr1 and expr2 are ExprIdx
                let expr1 = *expr1;
                let expr2 = *expr2;
                self.add_expr_idx(expr1);
                self.add_lident_idx(lid.txt);
                self.add_expr_idx(expr2);
            }
            ExpressionDesc::Pexp_ifthenelse(inner) => {
                let (ref cond, ref then_expr, ref else_expr) = **inner;
                // cond, then_expr, else_expr are ExprIdx
                let cond = *cond;
                let then_expr = *then_expr;
                self.add_expr_idx(cond);
                self.add_expr_idx(then_expr);
                if let Some(else_expr) = else_expr {
                    let else_expr = *else_expr;
                    self.add_expr_idx(else_expr);
                }
            }
            ExpressionDesc::Pexp_sequence(e1, e2) => {
                // e1 and e2 are ExprIdx
                let e1 = *e1;
                let e2 = *e2;
                self.add_expr_idx(e1);
                self.add_expr_idx(e2);
            }
            ExpressionDesc::Pexp_while(cond, body) => {
                // cond and body are ExprIdx
                let cond = *cond;
                let body = *body;
                self.add_expr_idx(cond);
                self.add_expr_idx(body);
            }
            ExpressionDesc::Pexp_for(inner) => {
                let (ref _pat, ref start, ref end, ref _dir, ref body) = **inner;
                // OCaml: Pexp_for (_, e1, e2, _, e3) - ignores the pattern
                // The for-loop pattern doesn't add dependencies
                // start, end, body are ExprIdx
                let start = *start;
                let end = *end;
                let body = *body;
                self.add_expr_idx(start);
                self.add_expr_idx(end);
                self.add_expr_idx(body);
            }
            ExpressionDesc::Pexp_for_of(inner) | ExpressionDesc::Pexp_for_await_of(inner) => {
                // Upstream #7887: pattern is `_` or var, contributes no deps.
                let (ref _pat, ref iterable, ref body) = **inner;
                let iterable = *iterable;
                let body = *body;
                self.add_expr_idx(iterable);
                self.add_expr_idx(body);
            }
            ExpressionDesc::Pexp_constraint(inner) => {
                let (ref expr, ref ty) = **inner;
                // expr is ExprIdx, ty is CoreTypeIdx
                let expr = *expr;
                let ty = *ty;
                self.add_expr_idx(expr);
                self.add_core_type_idx(ty);
            }
            ExpressionDesc::Pexp_coerce(inner) => {
                let (ref expr, ref ty1, ref ty2) = **inner;
                // expr is ExprIdx, ty1 is Option<CoreTypeIdx>, ty2 is CoreTypeIdx
                let expr = *expr;
                self.add_expr_idx(expr);
                if let Some(ty1) = ty1 {
                    self.add_core_type_idx(*ty1);
                }
                self.add_core_type_idx(*ty2);
            }
            ExpressionDesc::Pexp_object_get(inner) => {
                let (ref expr, ref _label) = **inner;
                // expr is ExprIdx
                let expr = *expr;
                self.add_expr_idx(expr);
            }
            ExpressionDesc::Pexp_object_set(inner) => {
                let (ref expr, _, ref value) = **inner;
                self.add_expr_idx(*expr);
                self.add_expr_idx(*value);
            }
            ExpressionDesc::Pexp_object_literal(fields) => {
                for (_, e) in fields.iter() {
                    self.add_expr_idx(*e);
                }
            }
            ExpressionDesc::Pexp_letmodule(inner) => {
                let (ref name, ref me, ref body) = **inner;
                // The module does not see its own name (depend.ml:320-322).
                let members = self.add_mod_expr_idx(*me);
                let start = self.scope.len();
                self.bind(self.arena.get_string(name.txt), members, false);
                self.add_expr_idx(*body);
                self.leave(start);
            }
            ExpressionDesc::Pexp_letexception(inner) => {
                let (ref ext_ctor, ref body) = **inner;
                self.add_extension_constructor(ext_ctor);
                // body is ExprIdx
                let body = *body;
                self.add_expr_idx(body);
            }
            ExpressionDesc::Pexp_assert(expr) => {
                // expr is ExprIdx
                let expr = *expr;
                self.add_expr_idx(expr);
            }
            ExpressionDesc::Pexp_newtype(inner) => {
                let (ref _name, ref body) = **inner;
                // body is ExprIdx
                let body = *body;
                self.add_expr_idx(body);
            }
            ExpressionDesc::Pexp_pack(me) => {
                // me is ModExprIdx
                let me = *me;
                self.add_mod_expr_idx(me);
            }
            ExpressionDesc::Pexp_open(inner) => {
                let (ref _override, ref lid, ref body) = **inner;
                let start = self.scope.len();
                self.open_module(lid.txt);
                self.add_expr_idx(*body);
                self.leave(start);
            }
            // depend.ml `Pexp_raw _ | Pexp_todo _ -> ()`.
            ExpressionDesc::Pexp_raw(_) | ExpressionDesc::Pexp_todo(_) => {}
            ExpressionDesc::Pexp_extension(ext) => self.handle_extension(ext),
            ExpressionDesc::Pexp_await(expr) => {
                self.add_lident_idx(self.arena.promise_await_lident());
                // expr is ExprIdx
                let expr = *expr;
                self.add_expr_idx(expr);
            }
            ExpressionDesc::Pexp_jsx_element(jsx) => {
                self.add_jsx_element(jsx);
            }
        }
    }

    fn add_jsx_element(&mut self, jsx: &'a crate::parser::ast::JsxElement) {
        use crate::parser::ast::{JsxElement, JsxTagName};

        match jsx {
            JsxElement::Fragment(frag) => {
                for child in &frag.children {
                    // child is ExprIdx
                    self.add_expr_idx(*child);
                }
            }
            JsxElement::Unary(elem) => {
                // Add dependency from tag name if it's a component
                // JSX components like <Foo /> are module references and use full path
                match &elem.tag_name.txt {
                    JsxTagName::Upper(lid) => {
                        self.add_lident_idx_full(*lid);
                    }
                    JsxTagName::QualifiedLower { path, .. } => {
                        self.add_lident_idx_full(*path);
                    }
                    JsxTagName::Lower(_) | JsxTagName::Invalid(_) => {}
                }
                for prop in &elem.props {
                    self.add_jsx_prop(prop);
                }
            }
            JsxElement::Container(elem) => {
                match &elem.tag_name_start.txt {
                    JsxTagName::Upper(lid) => {
                        self.add_lident_idx_full(*lid);
                    }
                    JsxTagName::QualifiedLower { path, .. } => {
                        self.add_lident_idx_full(*path);
                    }
                    JsxTagName::Lower(_) | JsxTagName::Invalid(_) => {}
                }
                for prop in &elem.props {
                    self.add_jsx_prop(prop);
                }
                for child in &elem.children {
                    // child is ExprIdx
                    self.add_expr_idx(*child);
                }
            }
        }
    }

    fn add_jsx_prop(&mut self, prop: &'a crate::parser::ast::JsxProp) {
        use crate::parser::ast::JsxProp;
        match prop {
            JsxProp::Punning { .. } => {}
            JsxProp::Value { value, .. } => {
                // value is ExprIdx
                self.add_expr_idx(*value);
            }
            JsxProp::Spreading { expr, .. } => {
                // expr is ExprIdx
                self.add_expr_idx(*expr);
            }
        }
    }

    // ========== Patterns ==========

    /// Add dependencies from a pattern, and to `unpacked` the modules that it
    /// unpacks.
    fn add_pattern(&mut self, pat: &'a Pattern, unpacked: &mut Vec<&'a str>) {
        match &pat.ppat_desc {
            PatternDesc::Ppat_any | PatternDesc::Ppat_var(_) | PatternDesc::Ppat_constant(_) => {}
            PatternDesc::Ppat_alias(pat_idx, _name) => {
                // pat is PatIdx
                let pat_idx = *pat_idx;
                self.add_pat_idx(pat_idx, unpacked);
            }
            PatternDesc::Ppat_interval(inner) => {
                let (_, _) = &**inner;
            }
            PatternDesc::Ppat_tuple(pats) | PatternDesc::Ppat_array(pats) => {
                for pat in self.arena.pat_list(*pats) {
                    // pat is PatIdx
                    self.add_pat_idx(*pat, unpacked);
                }
            }
            PatternDesc::Ppat_dict(entries) => {
                for entry in &**entries {
                    self.add_pat_idx(entry.pdp_pattern, unpacked);
                }
            }
            PatternDesc::Ppat_construct(lid, args) => {
                self.add_lident_idx(lid.txt);
                for arg in self.arena.pat_list(args.txt) {
                    self.add_pat_idx(*arg, unpacked);
                }
            }
            PatternDesc::Ppat_variant(inner) => {
                for arg in self.arena.pat_list(inner.1.txt) {
                    self.add_pat_idx(*arg, unpacked);
                }
            }
            PatternDesc::Ppat_record(inner) => {
                let (ref fields, ref _closed, ref record_rest) = **inner;
                for field in self.arena.pat_field_list(*fields) {
                    self.add_lident_idx(field.lid.txt);
                    // field.pat is PatIdx
                    self.add_pat_idx(field.pat, unpacked);
                }
                // OCaml Depend visits the rest pattern's type annotation
                // (compiler/ml/depend.ml:187): `...M.t as rest` records a
                // dependency on M.
                if let Some(rest) = record_rest
                    && let Some(rest_type) = rest.rest_type
                {
                    self.add_core_type_idx(rest_type);
                }
            }
            PatternDesc::Ppat_or(p1, p2) => {
                // p1 and p2 are PatIdx
                let p1 = *p1;
                let p2 = *p2;
                self.add_pat_idx(p1, unpacked);
                self.add_pat_idx(p2, unpacked);
            }
            PatternDesc::Ppat_constraint(inner) => {
                let (ref pat_idx, ref ty) = **inner;
                // pat is PatIdx, ty is CoreTypeIdx
                let pat_idx = *pat_idx;
                self.add_pat_idx(pat_idx, unpacked);
                self.add_core_type_idx(*ty);
            }
            PatternDesc::Ppat_type(lid) | PatternDesc::Ppat_variant_spread(lid) => {
                self.add_lident_idx(lid.txt);
            }
            PatternDesc::Ppat_unpack(name) => {
                unpacked.push(self.arena.get_string(name.txt));
            }
            PatternDesc::Ppat_exception(pat_idx) => {
                // pat is PatIdx
                let pat_idx = *pat_idx;
                self.add_pat_idx(pat_idx, unpacked);
            }
            PatternDesc::Ppat_extension(ext) => {
                self.handle_extension(ext);
            }
        }
    }

    // ========== Core Types ==========

    fn add_core_type(&mut self, ty: &'a CoreType) {
        match &ty.ptyp_desc {
            CoreTypeDesc::Ptyp_any | CoreTypeDesc::Ptyp_var(_) => {}
            CoreTypeDesc::Ptyp_arrow(inner) => {
                let (ref arg, ref ret, arity) = **inner;
                // OCaml Depend.add_type visits every n-ary arrow parameter
                // (compiler/ml/depend.ml:102-105); the compact payload keeps
                // only the first argument, so recover the full list here.
                for a in self.arena.nary_arrow_args(arg, arity).iter() {
                    self.add_core_type_idx(a.typ);
                }
                let ret = *ret;
                self.add_core_type_idx(ret);
            }
            CoreTypeDesc::Ptyp_tuple(tys) => {
                for ty in self.arena.type_list(*tys) {
                    // ty is CoreTypeIdx
                    self.add_core_type_idx(*ty);
                }
            }
            CoreTypeDesc::Ptyp_constr(inner) => {
                let (ref lid, ref args) = *inner;
                self.add_lident_idx(lid.txt);
                for arg in self.arena.type_list(*args) {
                    // arg is CoreTypeIdx
                    self.add_core_type_idx(*arg);
                }
            }
            CoreTypeDesc::Ptyp_object(inner) => {
                let (ref fields, ref _closed) = **inner;
                for field in fields {
                    match field {
                        ObjectField::Otag(_label, _attrs, ty) => {
                            // ty is CoreTypeIdx
                            self.add_core_type_idx(*ty);
                        }
                        ObjectField::Oinherit(ty) => {
                            // ty is CoreTypeIdx
                            self.add_core_type_idx(*ty);
                        }
                    }
                }
            }
            CoreTypeDesc::Ptyp_alias(inner) => {
                let (ref ty, ref _name) = **inner;
                // ty is CoreTypeIdx
                let ty = *ty;
                self.add_core_type_idx(ty);
            }
            CoreTypeDesc::Ptyp_variant(inner) => {
                let (ref rows, ref _closed, ref _labels) = **inner;
                for row in rows {
                    match row {
                        RowField::Rtag(_label, _attrs, _bool, groups) => {
                            for ty in groups.iter().flat_map(|group| group.txt.iter()) {
                                self.add_core_type_idx(*ty);
                            }
                        }
                        RowField::Rinherit(ty) => {
                            // ty is CoreTypeIdx
                            self.add_core_type_idx(*ty);
                        }
                    }
                }
            }
            CoreTypeDesc::Ptyp_poly(inner) => {
                let (ref _names, ref ty) = **inner;
                // ty is CoreTypeIdx
                let ty = *ty;
                self.add_core_type_idx(ty);
            }
            CoreTypeDesc::Ptyp_package(pkg_inner) => {
                let (ref lid, ref constraints) = **pkg_inner;
                self.add_lident_idx(lid.txt);
                // The names are those of the module type (depend.ml:133-135).
                for (_, ty) in constraints {
                    self.add_core_type_idx(*ty);
                }
            }
            CoreTypeDesc::Ptyp_extension(ext) => {
                self.handle_extension(ext);
            }
        }
    }

    // ========== Modules ==========

    /// Visit a module and give the modules in it. OCaml knows them only of a
    /// path and of a structure (depend.ml:440-457); here those of a constraint
    /// are known too.
    fn add_module_expr(&mut self, me: &'a ModuleExpr) -> Members {
        match &me.pmod_desc {
            ModuleExprDesc::Pmod_ident(lid) => self.add_module_path(lid.txt),
            ModuleExprDesc::Pmod_structure(str) => {
                let start = self.scope.len();
                self.add_structure(str);
                self.close(start)
            }
            ModuleExprDesc::Pmod_functor(inner) => {
                let (ref name, parameter, body) = **inner;
                if let Some(parameter) = parameter {
                    self.add_mod_type_idx(parameter);
                }
                let start = self.scope.len();
                self.bind(self.arena.get_string(name.txt), Members::default(), false);
                self.add_mod_expr_idx(body);
                self.leave(start);
                Members::default()
            }
            ModuleExprDesc::Pmod_apply(functor, argument) => {
                self.add_mod_expr_idx(*functor);
                self.add_mod_expr_idx(*argument);
                Members::default()
            }
            ModuleExprDesc::Pmod_constraint(me, mt) => {
                self.add_mod_expr_idx(*me);
                self.add_mod_type_idx(*mt)
            }
            ModuleExprDesc::Pmod_unpack(expr) => {
                self.add_expr_idx(*expr);
                Members::default()
            }
            ModuleExprDesc::Pmod_extension(ext) => {
                self.handle_extension(ext);
                Members::default()
            }
            ModuleExprDesc::Pmod_await(me) => self.add_mod_expr_idx(*me),
        }
    }

    /// Visit a module type and give the modules in a module of it
    /// (`add_modtype_binding`, depend.ml:387-396).
    fn add_module_type(&mut self, mt: &'a ModuleType) -> Members {
        match &mt.pmty_desc {
            ModuleTypeDesc::Pmty_ident(lid) => {
                // Pmty_ident uses add = add_parent (OCaml: add bv l)
                // For simple Lidents like `Tree` or `Intf`, this adds nothing (correct)
                self.add_lident_idx(lid.txt);
                Members::default()
            }
            ModuleTypeDesc::Pmty_alias(lid) => self.add_module_path(lid.txt),
            ModuleTypeDesc::Pmty_signature(sig) => {
                let start = self.scope.len();
                self.add_signature(sig);
                self.close(start)
            }
            ModuleTypeDesc::Pmty_functor(inner) => {
                let (ref name, parameter, result) = **inner;
                if let Some(parameter) = parameter {
                    self.add_mod_type_idx(parameter);
                }
                let start = self.scope.len();
                self.bind(self.arena.get_string(name.txt), Members::default(), false);
                self.add_mod_type_idx(result);
                self.leave(start);
                Members::default()
            }
            ModuleTypeDesc::Pmty_with(inner) => {
                let (mt, ref constraints) = **inner;
                self.add_mod_type_idx(mt);
                for constraint in constraints {
                    self.add_with_constraint(constraint);
                }
                // `with module M := N` takes a module out.
                Members::default()
            }
            ModuleTypeDesc::Pmty_typeof(me) => self.add_mod_expr_idx(*me),
            ModuleTypeDesc::Pmty_extension(ext) => {
                self.handle_extension(ext);
                Members::default()
            }
        }
    }

    fn add_with_constraint(&mut self, constraint: &'a WithConstraint) {
        match constraint {
            WithConstraint::Pwith_type(_lid, td) | WithConstraint::Pwith_typesubst(_lid, td) => {
                // OCaml: Pwith_type (_, td) -> add_type_declaration bv td
                // Only add dependencies from the type declaration, not the path being constrained
                // lid is the type path being constrained (e.g., `t` in `with type t = string`)
                // which is not an external dependency reference
                self.add_type_declaration(td);
            }
            WithConstraint::Pwith_module(_lid1, lid2)
            | WithConstraint::Pwith_modsubst(_lid1, lid2) => {
                // OCaml: Pwith_module (_, lid) -> addmodule bv lid
                // Only add the right-hand side (lid2) as a dependency
                // lid1 is the path being substituted (e.g., `Bar` in `with module Bar = Array`)
                // which is not an external dependency reference
                self.add_lident_idx_full(lid2.txt);
            }
        }
    }

    // ========== Declarations ==========

    fn add_value_description(&mut self, vd: &'a ValueDescription) {
        // pval_type is CoreTypeIdx
        self.add_core_type_idx(vd.pval_type);
    }

    fn add_type_declaration(&mut self, td: &'a TypeDeclaration) {
        for (ty, _variance) in &td.ptype_params {
            // ty is CoreTypeIdx
            self.add_core_type_idx(*ty);
        }
        for (ty1, ty2, _loc) in &td.ptype_cstrs {
            // ty1 and ty2 are CoreTypeIdx
            self.add_core_type_idx(*ty1);
            self.add_core_type_idx(*ty2);
        }
        match &td.ptype_kind {
            TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
            TypeKind::Ptype_variant(ctors) => {
                for ctor in ctors {
                    self.add_constructor_arguments(&ctor.pcd_args);
                    if let Some(res) = &ctor.pcd_res {
                        // res is CoreTypeIdx
                        self.add_core_type_idx(*res);
                    }
                }
            }
            TypeKind::Ptype_record(fields) => {
                for field in fields {
                    self.add_label_declaration(field);
                }
            }
        }
        if let Some(manifest) = &td.ptype_manifest {
            // manifest is CoreTypeIdx
            self.add_core_type_idx(*manifest);
        }
    }

    fn add_constructor_arguments(&mut self, args: &'a ConstructorArguments) {
        match args {
            ConstructorArguments::Pcstr_tuple(tys) => {
                for ty in tys {
                    // ty is CoreTypeIdx
                    self.add_core_type_idx(*ty);
                }
            }
            ConstructorArguments::Pcstr_record(fields) => {
                for field in fields {
                    self.add_label_declaration(field);
                }
            }
        }
    }

    fn add_label_declaration(&mut self, ld: &'a LabelDeclaration) {
        // pld_type is CoreTypeIdx
        self.add_core_type_idx(ld.pld_type);
    }

    fn add_type_extension(&mut self, te: &'a TypeExtension) {
        self.add_lident_idx(te.ptyext_path.txt);
        for (ty, _variance) in &te.ptyext_params {
            // ty is CoreTypeIdx
            self.add_core_type_idx(*ty);
        }
        for ctor in &te.ptyext_constructors {
            self.add_extension_constructor(ctor);
        }
    }

    fn add_extension_constructor(&mut self, ec: &'a ExtensionConstructor) {
        match &ec.pext_kind {
            ExtensionConstructorKind::Pext_decl(args, res) => {
                self.add_constructor_arguments(args);
                if let Some(res) = res {
                    // res is CoreTypeIdx
                    self.add_core_type_idx(*res);
                }
            }
            ExtensionConstructorKind::Pext_rebind(lid) => {
                self.add_lident_idx(lid.txt);
            }
        }
    }

    fn add_module_type_declaration(&mut self, mtd: &'a ModuleTypeDeclaration) {
        if let Some(mt) = &mtd.pmtd_type {
            // mt is ModTypeIdx
            self.add_mod_type_idx(*mt);
        }
    }

    fn add_case(&mut self, case: &'a Case) {
        let start = self.scope.len();
        self.bind_pattern(case.pc_lhs);
        if let Some(guard) = case.pc_guard {
            self.add_expr_idx(guard);
        }
        self.add_expr_idx(case.pc_rhs);
        self.leave(start);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_arena::{LocIdx, Located};
    use crate::parser::ast::Attributes;

    /// Parse a dotted string like "Foo.Bar.baz" into a Longident using the arena.
    fn parse_longident(arena: &mut ParseArena, s: &str) -> Longident {
        let parts: Vec<&str> = s.split('.').collect();
        let mut lid = Longident::Lident(arena.intern_string(parts[0]));
        for part in &parts[1..] {
            lid = Longident::Ldot(Box::new(lid), arena.intern_string(part));
        }
        lid
    }

    fn make_ident_expr(arena: &mut ParseArena, lid: Longident) -> ExprIdx {
        let lid_idx = arena.push_longident(lid);
        let expr = Expression {
            pexp_desc: ExpressionDesc::Pexp_ident(Located {
                txt: lid_idx,
                loc: LocIdx::none(),
            }),
            pexp_loc: LocIdx::none(),
            pexp_attributes: Attributes::new(),
        };
        arena.push_expr(expr)
    }

    fn make_eval_item(expr_idx: ExprIdx) -> StructureItem {
        StructureItem {
            pstr_desc: StructureItemDesc::Pstr_eval(Box::new((expr_idx, Attributes::new()))),
            pstr_loc: LocIdx::none(),
        }
    }

    /// A file's own `-open` is the only trace of the module it opens, so it
    /// must order the two; the flags after another item are not read.
    #[test]
    fn own_open_flags_are_dependencies() {
        let deps = |source: &str, interface: bool| {
            let mut parser = crate::parser::Parser::new("User.res", source);
            let deps = if interface {
                let signature = crate::parser::module::parse_signature(&mut parser);
                extract_signature_deps(parser.arena(), &signature)
            } else {
                let structure = crate::parser::module::parse_structure(&mut parser);
                extract_structure_deps(parser.arena(), &structure)
            };
            deps.into_iter().collect::<Vec<_>>()
        };
        let flags = r#"@@config({flags: ["-w", "-8", "-open", "Low", "-open", "Up.M"]})"#;
        assert_eq!(
            deps(&format!("{flags}\nlet x = one"), false),
            ["Low", "Up.M"]
        );
        assert_eq!(deps(&format!("{flags}\nlet x: t"), true), ["Low", "Up.M"]);
        assert_eq!(
            deps(
                &format!("@@warning(\"-8\")\n{flags}\nlet x = Low.one"),
                false
            ),
            ["Low", "Up.M"]
        );
        assert!(deps(&format!("let y = 1\n{flags}"), false).is_empty());
    }

    #[test]
    fn test_simple_module_reference() {
        // Test: Array.map extracts "Array"
        let mut arena = ParseArena::default();
        let lid = parse_longident(&mut arena, "Array.map");
        let expr_idx = make_ident_expr(&mut arena, lid);
        let structure = vec![make_eval_item(expr_idx)];

        let deps = extract_structure_deps(&arena, &structure);
        assert_eq!(deps.len(), 1);
        assert!(deps.contains("Array"));
    }

    #[test]
    fn test_nested_module_reference() {
        // Test: Belt.Array.map extracts "Belt" and, like depend.ml
        // `add_path` for a qualified free path, "Belt.Array".
        let mut arena = ParseArena::default();
        let lid = parse_longident(&mut arena, "Belt.Array.map");
        let expr_idx = make_ident_expr(&mut arena, lid);
        let structure = vec![make_eval_item(expr_idx)];

        let deps = extract_structure_deps(&arena, &structure);
        assert_eq!(deps.len(), 2);
        assert!(deps.contains("Belt"));
        assert!(deps.contains("Belt.Array"));
    }

    #[test]
    fn test_lowercase_identifier_ignored() {
        // Test: lowercase identifiers are not module references
        let mut arena = ParseArena::default();
        let foo_idx = arena.intern_string("foo");
        let lid = Longident::lident(foo_idx);
        let expr_idx = make_ident_expr(&mut arena, lid);
        let structure = vec![make_eval_item(expr_idx)];

        let deps = extract_structure_deps(&arena, &structure);
        assert!(deps.is_empty());
    }

    #[test]
    fn test_uppercase_simple_identifier_ignored() {
        // Test: Simple uppercase identifiers like `None` or `Some` are NOT module references
        // OCaml's add_parent only adds the parent of dotted paths, not simple Lidents
        let mut arena = ParseArena::default();
        let none_idx = arena.intern_string("None");
        let lid = Longident::lident(none_idx);
        let expr_idx = make_ident_expr(&mut arena, lid);
        let structure = vec![make_eval_item(expr_idx)];

        let deps = extract_structure_deps(&arena, &structure);
        // None is a simple identifier, not Foo.None, so it's not a module reference
        assert!(
            deps.is_empty(),
            "Simple uppercase identifier 'None' should not be a dependency"
        );
    }

    #[test]
    fn test_multiple_modules() {
        // Test: multiple module references are collected
        let mut arena = ParseArena::default();
        let lid1 = parse_longident(&mut arena, "Array.map");
        let lid2 = parse_longident(&mut arena, "Belt.Array.get");
        let lid3 = parse_longident(&mut arena, "Js.log");
        let e1 = make_ident_expr(&mut arena, lid1);
        let e2 = make_ident_expr(&mut arena, lid2);
        let e3 = make_ident_expr(&mut arena, lid3);
        let structure = vec![make_eval_item(e1), make_eval_item(e2), make_eval_item(e3)];

        let deps = extract_structure_deps(&arena, &structure);
        assert_eq!(deps.len(), 4);
        assert!(deps.contains("Array"));
        assert!(deps.contains("Belt"));
        assert!(deps.contains("Belt.Array"));
        assert!(deps.contains("Js"));
    }

    #[test]
    fn test_sorted_output() {
        // Test: output is sorted alphabetically
        let mut arena = ParseArena::default();
        let lid1 = parse_longident(&mut arena, "Zebra.x");
        let lid2 = parse_longident(&mut arena, "Alpha.y");
        let lid3 = parse_longident(&mut arena, "Middle.z");
        let e1 = make_ident_expr(&mut arena, lid1);
        let e2 = make_ident_expr(&mut arena, lid2);
        let e3 = make_ident_expr(&mut arena, lid3);
        let structure = vec![make_eval_item(e1), make_eval_item(e2), make_eval_item(e3)];

        let deps = extract_structure_deps(&arena, &structure);
        let deps_vec: Vec<_> = deps.into_iter().collect();
        assert_eq!(deps_vec, vec!["Alpha", "Middle", "Zebra"]);
    }

    #[test]
    fn test_predef_filtered() {
        // Test: *predef* is filtered out
        let arena = ParseArena::default();
        let mut collector = DependencyCollector::new(&arena);
        collector.deps.insert("*predef*".to_string());
        collector.deps.insert("Array".to_string());

        let deps = collector.finish();
        assert_eq!(deps.len(), 1);
        assert!(deps.contains("Array"));
        assert!(!deps.contains("*predef*"));
    }

    #[test]
    fn test_empty_string_filtered() {
        // Test: empty strings are filtered out
        let arena = ParseArena::default();
        let mut collector = DependencyCollector::new(&arena);
        collector.deps.insert(String::new());
        collector.deps.insert("Array".to_string());

        let deps = collector.finish();
        assert_eq!(deps.len(), 1);
        assert!(deps.contains("Array"));
    }

    #[test]
    fn test_deduplicated() {
        // Test: duplicate modules are deduplicated
        let mut arena = ParseArena::default();
        let lid1 = parse_longident(&mut arena, "Array.map");
        let lid2 = parse_longident(&mut arena, "Array.length");
        let lid3 = parse_longident(&mut arena, "Array.get");
        let e1 = make_ident_expr(&mut arena, lid1);
        let e2 = make_ident_expr(&mut arena, lid2);
        let e3 = make_ident_expr(&mut arena, lid3);
        let structure = vec![make_eval_item(e1), make_eval_item(e2), make_eval_item(e3)];

        let deps = extract_structure_deps(&arena, &structure);
        assert_eq!(deps.len(), 1);
        assert!(deps.contains("Array"));
    }

    #[test]
    fn test_nested_module_bindings_do_not_leak_to_outer_scope() {
        let source = r#"
module Stdlib = {
  module Array = {
    let x = 1
  }
}

let y = Array.length
"#;
        let mut parser = crate::parser::state::Parser::new("scope.res", source);
        let structure = crate::parser::module::parse_structure(&mut parser);
        let arena = parser.into_arena();

        let deps = extract_structure_deps(&arena, &structure);
        assert_eq!(deps.len(), 1);
        assert!(deps.contains("Array"));
    }

    #[test]
    fn test_open_brings_local_submodules_into_scope() {
        let source = r#"
module Stdlib = {
  module Type = {
    let typeof = x => x
  }
}

open Stdlib
let y = Type.typeof
"#;
        let mut parser = crate::parser::state::Parser::new("open_scope.res", source);
        let structure = crate::parser::module::parse_structure(&mut parser);
        let arena = parser.into_arena();

        let deps = extract_structure_deps(&arena, &structure);
        assert!(deps.is_empty());
    }

    fn deps_of(source: &str) -> String {
        let mut parser = crate::parser::state::Parser::new("scope.res", source);
        let structure = crate::parser::module::parse_structure(&mut parser);
        let arena = parser.into_arena();
        extract_structure_deps(&arena, &structure)
            .into_iter()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// The whole list of each program. A unit that is missing in it is compiled
    /// too late, and one too many can close a cycle. OCaml has the same list but
    /// where its own is given: it does not know the modules of a constraint and
    /// of a recursive module, passes over a local exception, and lets a pattern
    /// of a group hide a unit from the next one.
    #[test]
    #[rustfmt::skip]
    fn a_local_module_is_no_dependency_where_it_is_in_scope() {
        for (source, expected) in [
            (r#"let f = () => {
  module A = {include A}
  A.f()
}"#, "A"),
            (r#"module A = {include A}
let x = A.f"#, "A"),
            (r#"let f = () => {
  module A = {}
  A.f()
}"#, ""),
            (r#"let f = () => {
  module A = {
    module B = {}
  }
  B.x
}
let g = B.x
let h = A.x"#, "A B"),
            (r#"module A = {
  let f = () => {
    module B = {}
    B.x
  }
}
open A
let x = B.x"#, "B"),
            (r#"module A = {
  module B = {}
}
let f = () => {
  module A = {}
  open A
  B.x
}
let g = () => {
  open A
  B.x
}"#, "B"),
            (r#"module A = {
  module B = {}
}
module A = {}
open A
let x = B.x"#, "B"),
            (r#"module A = {
  module B = {}
}
let f = () => {
  module A = {}
  A.x
}
open A
let x = B.x"#, ""),
            (r#"module rec A: {let x: int} = {let x = B.x}
and B: {let x: int} = {let x = A.x}"#, ""),
            // OCaml has `C`.
            (r#"module rec A: {module C: {let x: int}} = {module C = {let x = 1}}
open A
let x = C.x"#, ""),
            // The substitution takes `A` out of the module.
            (r#"module M: {module A: {}
module B: {}} with module A := C = {}
open M
let x = A.x
let y = B.x"#, "A B C"),
            // OCaml has no list.
            (r#"let f = (a, b) => {
  let module(P: S) = a
  and z: P.t = b
  (P.y, z)
}"#, "P"),
            (r#"module type S = {
  module A: {type t}
  let x: A.t
}
let y: A.t = 1"#, "A"),
            (r#"module type S = {
  module A: module type of A
}"#, "A"),
            (r#"module type S = {
  open U
  include V.S
  let x: W.t
}"#, "U V W"),
            (r#"module type S = {
  include {module A: {type t}}
  let x: A.t
}"#, ""),
            (r#"module F = (A: A.S) => {let x = A.x}
let y = B.x"#, "A B"),
            (r#"module F = (A: {}) => {let x = A.x}
let y = A.x"#, "A"),
            (r#"module type F = (A: {type t}) => {let x: A.t}
let y: A.t = 1"#, "A"),
            (r#"module F = (P: {}) => {
  module B = {}
}
open F
let x = B.x"#, "B"),
            (r#"module A = {
  module B = {}
}
include A
let x = B.x"#, ""),
            (r#"module A = {
  module B = {
    module C = {}
  }
}
include A.B
let x = C.x"#, ""),
            (r#"module A = {
  include {module B = {}}
}
open A
let x = B.x"#, ""),
            (r#"module A = {
  open U
  module B = {}
}
module C = A
open C
let x = B.x"#, "U"),
            (r#"module A = {
  module B = {}
}
include F(A)
let x = B.x"#, "B F"),
            (r#"module A = {
  module B = {}
}
let f = () => {
  open A
  B.x
}
let g = B.x"#, "B"),
            (r#"module A = {
  module B = {}
}
module C = {
  open A
}
open C
let x = B.x"#, "B"),
            (r#"module A = {
  module B = {
    module C = {}
  }
}
open A.B
let x = C.x"#, ""),
            (r#"module A = {}
open A.B
let x = C.x"#, "C"),
            (r#"open U.V
let x = C.x"#, "C U U.V"),
            (r#"module A: {let x: int} = {
  module B = {}
  let x = 1
}
open A
let x = B.x"#, "B"),
            // OCaml has `B`.
            (r#"module A: {module B: {let x: int}} = {module B = {let x = 1}}
open A
let x = B.x"#, ""),
            (r#"module type S = {}
module A: S = {
  module B = {}
}
open A
let x = B.x"#, "B"),
            (r#"let f = (x, y) => {
  let module(A: S) = x
  A.x
}
let g = A.x"#, "A"),
            (r#"let module(A: S) = A.x
let y = A.y"#, "A"),
            (r#"let f = (module(A: S), ~y=A.x) => A.y
let g = B.x"#, "B"),
            (r#"let f = (~y=A.x, module(A: S)) => A.y"#, "A"),
            (r#"let f = x =>
  switch x {
  | module(A: S) if A.b => A.x
  | _ => A.y
  }"#, "A"),
            (r#"module A = {
  let module(B: S) = 1
}
open A
let x = B.x"#, "B"),
            // OCaml has `A`.
            (r#"let f = () => {
  exception A(B.t)
  A.x
}"#, "A B"),
            (r#"type t = module(U.S with type t = V.t)"#, "U V"),
        ] {
            assert_eq!(deps_of(source), expected, "{source}");
        }
    }

    /// An include of a module with twice the modules of another, again and
    /// again, keeps one of each name.
    #[test]
    fn repeated_includes_do_not_repeat_the_modules() {
        let mut source = String::from("module A0 = {module X = {}}\n");
        for at in 1..40 {
            source += &format!("module A{at} = {{include A{0}\ninclude A{0}}}\n", at - 1);
        }
        source += "open A39\nlet x = X.y";
        assert_eq!(deps_of(&source), "");
    }

    #[test]
    fn direct_promises_keep_implicit_dependencies_and_unpack_scope() {
        for (source, expected) in [
            ("let f = async p => await p", true),
            ("module Primitive_promise = {}\nlet f = async p => await p", false),
            ("module type S = {}\nlet f = async (module(Primitive_promise: S)) => 1", false),
        ] {
            let mut parser = crate::parser::state::Parser::new("promise.res", source);
            let structure = crate::parser::module::parse_structure(&mut parser);
            let arena = parser.into_arena();
            let deps = extract_structure_deps(&arena, &structure);
            assert_eq!(deps.contains("Primitive_promise"), expected, "{source}: {deps:?}");
        }
    }

    #[test]
    fn test_empty_structure() {
        let arena = ParseArena::default();
        let deps = extract_structure_deps(&arena, &[]);
        assert!(deps.is_empty());
    }

    #[test]
    fn test_empty_signature() {
        let arena = ParseArena::default();
        let deps = extract_signature_deps(&arena, &[]);
        assert!(deps.is_empty());
    }
}
