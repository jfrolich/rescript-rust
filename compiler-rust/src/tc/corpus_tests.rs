//! The type declarations of the runtime library and of `tests/tests` as they
//! stand, judged by both checkers (R5a-2b; CHECKER_REWRITE.md 10.18). Each
//! file is compiled by today's checker with the interfaces of the files before
//! it; the new checker gets those interfaces as segments and checks the groups
//! of type declarations of the file, in its structures and signatures, in
//! place: the opens and the local modules around them are followed, and
//! everything else a file has is passed over, because no slice checks it yet.
//! What is passed over and names a type is counted, by why.

use super::decl_oracle::*;
use super::graph::NONE;
use super::name_table::Name;
use super::names::ModuleShape;
use super::scope::{Binder, BinderKind, Key, Namespace, Resolved, ResolvedKind};
use super::unit::{Worker, scan_group};
use super::walk::typetexp::arrow_params;
use super::{Declined, Stop};
use crate::binary_ast::ppx;
use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
use crate::cmi::portable_types::{PortablePersStruct, internalize_pers_struct};
use crate::context::IdGenerator;
use crate::driver::{
    CheckerChoice, CompilerOptions, compile_source_in_process,
    typecheck_interface_source_in_process,
};
use crate::parse_arena::{CoreTypeIdx, ModExprIdx, ModTypeIdx, ParseArena};
use crate::parser::ast::*;
use crate::parser::longident::Longident;
use crate::parser::{Parser, module};
use crate::types::context::TypeContext;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;

/// The texts of a unit: its implementation, its interface.
#[derive(Clone, Default)]
pub(super) struct Unit {
    pub implementation: Option<String>,
    pub interface: Option<String>,
}

/// The `.res` and `.resi` files below `directory`, by module name.
pub(super) fn units_below(directory: &Path, units: &mut BTreeMap<String, Unit>) {
    let mut entries: Vec<_> = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if path.is_dir() {
            if !matches!(name.as_str(), "lib" | "node_modules") {
                units_below(&path, units);
            }
            continue;
        }
        let Some((module, extension)) = name.rsplit_once('.') else {
            continue;
        };
        if module.contains('.') || !matches!(extension, "res" | "resi") {
            continue;
        }
        let module = module[..1].to_uppercase() + &module[1..];
        let unit = units.entry(module).or_default();
        let text = crate::source_text::latin1_bytes_to_string(std::fs::read(&path).unwrap());
        match extension {
            "res" => unit.implementation = Some(text),
            _ => unit.interface = Some(text),
        }
    }
}

/// The units, each after those whose name its text has: a superset of what it
/// reads. A cycle of such names is cut where it closes.
pub(super) fn in_order(units: &BTreeMap<String, Unit>) -> Vec<String> {
    fn visit(
        name: &str,
        units: &BTreeMap<String, Unit>,
        seen: &mut BTreeSet<String>,
        out: &mut Vec<String>,
    ) {
        if !seen.insert(name.to_string()) {
            return;
        }
        let unit = &units[name];
        let texts = [&unit.interface, &unit.implementation];
        let mut named = BTreeSet::new();
        for text in texts.into_iter().flatten() {
            // Not in a comment: a line comment is cut.
            for line in text.lines() {
                let line = line.split("//").next().unwrap();
                for word in line.split(|c: char| !c.is_alphanumeric() && c != '_') {
                    if word != name && units.contains_key(word) {
                        named.insert(word.to_string());
                    }
                }
            }
        }
        for other in named {
            visit(&other, units, seen, out);
        }
        out.push(name.to_string());
    }
    let (mut seen, mut out) = (BTreeSet::new(), Vec::new());
    for name in units.keys() {
        visit(name, units, &mut seen, &mut out);
    }
    out
}

/// Why a group is not judged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Passed {
    /// It names something the walk here does not build: what an `include`
    /// brings, a functor's application, a module with a type constraint, a
    /// type the compiler generates, or a type of a group that declined.
    Context,
    /// It is in a functor or in a module with a type constraint: nothing
    /// publishes it as it is written.
    Hidden,
}

/// What the groups of a corpus said.
#[derive(Clone, Debug, Default)]
pub(crate) struct Counts {
    /// Files today's checker compiles, and files it refuses.
    pub files: u32,
    pub refused_files: u32,
    pub groups: u32,
    /// Accepted by both, each declaration with one text.
    pub same: u32,
    /// Accepted by both; a later declaration of the name hides one of the
    /// group, so the signature does not have it.
    pub verdict_only: u32,
    pub different: Vec<String>,
    /// Of `same`, those that share other nodes among the types of their members.
    pub shared_otherwise: Vec<String>,
    pub declined: BTreeMap<String, u32>,
    pub passed: BTreeMap<Passed, u32>,
    /// Of `same` and `verdict_only`, those with a path of more than one
    /// component or a type of another unit, which declined before R5a-2b.
    pub newly: u32,
}

/// A canonical text with each node that is no variable written out where it is met
/// again, but for one inside itself. O(the text written out).
fn unshared(text: &str) -> String {
    let mut out = String::new();
    let mut nodes: BTreeMap<&str, String> = BTreeMap::new();
    let mut open: Vec<Option<(&str, usize)>> = Vec::new();
    let mut rest = text;
    let mut quoted = false;
    while let Some(first) = rest.chars().next() {
        let after = &rest[first.len_utf8()..];
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let (number, behind) = after.split_at(digits);
        rest = after;
        match first {
            '\\' if quoted => {
                out.push(first);
                let next = after.chars().next().expect("an escaped character");
                out.push(next);
                rest = &after[next.len_utf8()..];
            }
            '"' => {
                quoted = !quoted;
                out.push(first);
            }
            _ if quoted => out.push(first),
            '&' if digits != 0 && behind.starts_with('(') => {
                open.push(Some((number, out.len())));
                out.push('(');
                rest = &behind[1..];
            }
            '@' if digits != 0 => {
                match nodes.get(number) {
                    Some(node) => out.push_str(node),
                    None => out.push_str(&format!("@{number}")),
                }
                rest = behind;
            }
            '(' => {
                open.push(None);
                out.push(first);
            }
            ')' => {
                out.push(first);
                if let Some(Some((number, start))) = open.pop() {
                    nodes.insert(number, out[start..].to_owned());
                }
            }
            _ => out.push(first),
        }
    }
    out
}

/// The declarations of a canonical signature by path, each as its own lines
/// at the left margin; what a module type or a functor has is left out.
fn declarations(canonical: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    // The modules around a line: their indentation, and their path or `None`.
    let mut around: Vec<(usize, Option<String>)> = Vec::new();
    let mut current: Option<(usize, String)> = None;
    for line in canonical.lines() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if let Some((at, path)) = &current {
            if indent > *at {
                let text: &mut String = out.get_mut(path).unwrap();
                text.push_str(&line[*at..]);
                text.push('\n');
                continue;
            }
            current = None;
        }
        while around.last().is_some_and(|(at, _)| *at >= indent) {
            around.pop();
        }
        let inside = around.iter().all(|(_, path)| path.is_some());
        let prefix = around
            .last()
            .and_then(|(_, path)| path.clone())
            .unwrap_or_default();
        let mut words = trimmed.split(' ');
        match (words.next(), words.next()) {
            (Some("type"), Some(name)) if inside => {
                let path = format!("{prefix}{name}");
                out.insert(path.clone(), format!("{trimmed}\n"));
                current = Some((indent, path));
            }
            (Some("module"), Some(name)) => {
                around.push((indent, inside.then(|| format!("{prefix}{name}."))));
            }
            (Some("modtype" | "functor"), _) => around.push((indent, None)),
            _ => {}
        }
    }
    out
}

/// One walk of a file with the new checker.
struct Walk<'a> {
    side: &'a mut NewSide,
    arena: &'a ParseArena,
    /// By the order of the walk: the groups found to decline before, which
    /// are not checked again (a unit that declines is dropped).
    stopped: &'a BTreeMap<u32, Result<Declined, Passed>>,
    group: u32,
    /// The names bound to something this walk does not build, by namespace.
    unbuilt: BTreeSet<(bool, String)>,
    /// Those of the whole file, for a path that goes through a module.
    ever: BTreeSet<String>,
    /// Something brought names nobody knows.
    unknown: bool,
    prefix: String,
    /// The number of the module the walk is in, among those of the file (`OwnTypes`).
    module: u32,
    judged: Vec<(Vec<(String, String)>, bool)>,
}

/// The walk ended at a group that has no answer; the file is walked again
/// without it. The error is a verdict.
struct Again(u32, Result<Declined, Passed>);
enum Ended {
    Again(Again),
    Refused(String),
}

impl Walk<'_> {
    fn text(&self, at: crate::intern::StrIdx) -> String {
        self.arena.get_string(at).to_string()
    }

    fn name(&mut self, text: &str) -> Name {
        self.side.scopes.names.intern(text)
    }

    fn mark(&mut self, module: bool, name: &str) {
        self.unbuilt.insert((module, name.to_string()));
        self.ever.insert(name.to_string());
    }

    fn components(&self, lid: &Longident) -> Option<Vec<String>> {
        let (mut out, mut rest) = (Vec::new(), lid);
        loop {
            match rest {
                Longident::Lident(name) => {
                    out.push(self.text(*name));
                    out.reverse();
                    return Some(out);
                }
                Longident::Ldot(prefix, name) => {
                    out.push(self.text(*name));
                    rest = prefix;
                }
                Longident::Lapply(..) => return None,
            }
        }
    }

    /// The module a path names, when nothing unbuilt is on it.
    fn module(&mut self, lid: crate::parse_arena::LidentIdx) -> Option<(String, Resolved)> {
        let path = self.components(self.arena.get_longident(lid))?;
        if self.unbuilt.contains(&(true, path[0].clone())) {
            return None;
        }
        let names: Vec<Name> = path.iter().map(|name| self.name(name)).collect();
        let NewSide { worker, units, .. } = &mut *self.side;
        let scopes = &mut worker.scopes;
        let found = scopes.lookup_path(Namespace::Module, &names, &mut Vec::new(), units);
        Some((path.join("."), found.ok()?.item))
    }

    fn bind(&mut self, name: &str, kind: BinderKind, payload: u32) -> Binder {
        let key = Key::new(self.name(name), Namespace::Module);
        let scopes = &mut self.side.scopes;
        let binder = scopes.binders.push(key, payload, NONE, kind);
        scopes.bind(binder);
        self.unbuilt.remove(&(true, name.to_string()));
        binder
    }

    fn alias(&mut self, name: &str, lid: crate::parse_arena::LidentIdx) {
        match self.module(lid) {
            Some((_, module)) => {
                self.bind(name, BinderKind::ModuleAlias, module.0);
            }
            None => self.mark(true, name),
        }
    }

    fn open(&mut self, lid: crate::parse_arena::LidentIdx) {
        let structure = self.module(lid).filter(|(_, module)| {
            let NewSide { worker, units, .. } = &mut *self.side;
            let scopes = &mut worker.scopes;
            matches!(
                scopes.module_shape(*module, units),
                Ok(ModuleShape::Structure(_))
            )
        });
        match structure {
            Some((path, _)) => self.side.open(&path),
            None => self.unknown = true,
        }
    }

    /// The names an `include` of a path brings are bound to nothing here.
    fn include(&mut self, lid: Option<crate::parse_arena::LidentIdx>) {
        let table = lid
            .and_then(|lid| self.module(lid))
            .and_then(|(_, module)| {
                let NewSide { worker, units, .. } = &mut *self.side;
                let scopes = &mut worker.scopes;
                match scopes.module_shape(module, units) {
                    Ok(ModuleShape::Structure(table)) => Some(table),
                    _ => None,
                }
            });
        let Some(table) = table else {
            self.unknown = true;
            return;
        };
        for (key, _) in self.side.scopes.members_of(table) {
            let module = key.namespace() == Namespace::Module as u32;
            if module || key.namespace() == Namespace::Type as u32 {
                let name = self.side.scopes.names.text(key.name()).to_string();
                self.mark(module, &name);
            }
        }
    }

    fn structure(&mut self, items: &[StructureItem]) -> Result<(), Ended> {
        let arena = self.arena;
        for item in items {
            match &item.pstr_desc {
                StructureItemDesc::Pstr_type(group) => {
                    self.type_group(group.0 == RecFlag::Recursive, &group.1)?;
                }
                StructureItemDesc::Pstr_module(binding) => {
                    let name = self.text(binding.pmb_name.txt);
                    match &arena.get_mod_expr(binding.pmb_expr).pmod_desc {
                        ModuleExprDesc::Pmod_structure(items) => {
                            self.inside(&name, |walk| walk.structure(items))?;
                        }
                        ModuleExprDesc::Pmod_ident(lid) => self.alias(&name, lid.txt),
                        _ => {
                            self.hidden_expression(binding.pmb_expr)?;
                            self.mark(true, &name);
                        }
                    }
                }
                StructureItemDesc::Pstr_recmodule(bindings) => {
                    for binding in bindings.iter() {
                        self.hidden_expression(binding.pmb_expr)?;
                        let name = self.text(binding.pmb_name.txt);
                        self.mark(true, &name);
                    }
                }
                StructureItemDesc::Pstr_open(open) => self.open(open.popen_lid.txt),
                StructureItemDesc::Pstr_include(include) => {
                    match &arena.get_mod_expr(include.pincl_mod).pmod_desc {
                        ModuleExprDesc::Pmod_ident(lid) => self.include(Some(lid.txt)),
                        _ => {
                            self.hidden_expression(include.pincl_mod)?;
                            self.include(None);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn signature(&mut self, items: &[SignatureItem]) -> Result<(), Ended> {
        let arena = self.arena;
        for item in items {
            match &item.psig_desc {
                SignatureItemDesc::Psig_type(group) => {
                    self.type_group(group.0 == RecFlag::Recursive, &group.1)?;
                }
                SignatureItemDesc::Psig_module(declaration) => {
                    let name = self.text(declaration.pmd_name.txt);
                    match &arena.get_mod_type(declaration.pmd_type).pmty_desc {
                        ModuleTypeDesc::Pmty_signature(items) => {
                            self.inside(&name, |walk| walk.signature(items))?;
                        }
                        ModuleTypeDesc::Pmty_alias(lid) => self.alias(&name, lid.txt),
                        _ => {
                            self.hidden_type(declaration.pmd_type)?;
                            self.mark(true, &name);
                        }
                    }
                }
                SignatureItemDesc::Psig_recmodule(declarations) => {
                    for declaration in declarations.iter() {
                        self.hidden_type(declaration.pmd_type)?;
                        let name = self.text(declaration.pmd_name.txt);
                        self.mark(true, &name);
                    }
                }
                SignatureItemDesc::Psig_open(open) => self.open(open.popen_lid.txt),
                SignatureItemDesc::Psig_include(_) => self.include(None),
                _ => {}
            }
        }
        Ok(())
    }

    /// The items of a module written out, then the module bound.
    fn inside(
        &mut self,
        name: &str,
        items: impl FnOnce(&mut Self) -> Result<(), Ended>,
    ) -> Result<(), Ended> {
        let unbuilt = self.unbuilt.clone();
        let (unknown, length) = (self.unknown, self.prefix.len());
        self.prefix.push_str(name);
        self.prefix.push('.');
        self.side.scopes.enter();
        let mark = self.side.scopes.log_mark();
        let module = self.side.st.foreign.own.enter(self.module);
        let around = std::mem::replace(&mut self.module, module);
        items(self)?;
        self.module = around;
        let table = self.side.scopes.seal(mark);
        self.side.scopes.leave();
        self.side.st.foreign.own.leave(module, table.0);
        self.prefix.truncate(length);
        self.unbuilt = unbuilt;
        self.unknown = unknown;
        let binder = self.bind(name, BinderKind::Module, table.0);
        self.side.st.foreign.own.name(binder.0);
        Ok(())
    }

    /// Count the groups of a module nobody publishes as it is written.
    fn hidden_expression(&mut self, at: ModExprIdx) -> Result<(), Ended> {
        match &self.arena.get_mod_expr(at).pmod_desc {
            ModuleExprDesc::Pmod_structure(items) => {
                for item in items.iter() {
                    match &item.pstr_desc {
                        StructureItemDesc::Pstr_type(_) => self.pass(Passed::Hidden)?,
                        StructureItemDesc::Pstr_module(inner) => {
                            self.hidden_expression(inner.pmb_expr)?;
                        }
                        _ => {}
                    }
                }
                Ok(())
            }
            ModuleExprDesc::Pmod_functor(functor) => self.hidden_expression(functor.2),
            ModuleExprDesc::Pmod_apply(functor, argument) => {
                self.hidden_expression(*functor)?;
                self.hidden_expression(*argument)
            }
            ModuleExprDesc::Pmod_constraint(inner, _) | ModuleExprDesc::Pmod_await(inner) => {
                self.hidden_expression(*inner)
            }
            _ => Ok(()),
        }
    }

    fn hidden_type(&mut self, at: ModTypeIdx) -> Result<(), Ended> {
        if let ModuleTypeDesc::Pmty_signature(items) = &self.arena.get_mod_type(at).pmty_desc {
            for item in items.iter() {
                if let SignatureItemDesc::Psig_type(_) = &item.psig_desc {
                    self.pass(Passed::Hidden)?;
                }
            }
        }
        Ok(())
    }

    /// The next group is not judged.
    fn pass(&mut self, why: Passed) -> Result<(), Ended> {
        let group = self.group;
        self.group += 1;
        if self.stopped.contains_key(&group) {
            return Ok(());
        }
        Err(Ended::Again(Again(group, Err(why))))
    }

    /// The first components of the type paths below an annotation, and
    /// whether one is a path of more components.
    fn names(&self, at: CoreTypeIdx, out: &mut Vec<Vec<String>>) {
        let arena = self.arena;
        match &arena.get_core_type(at).ptyp_desc {
            CoreTypeDesc::Ptyp_any
            | CoreTypeDesc::Ptyp_var(_)
            | CoreTypeDesc::Ptyp_package(_)
            | CoreTypeDesc::Ptyp_extension(_) => {}
            CoreTypeDesc::Ptyp_arrow(arrow) => {
                arrow_params(arena, &arrow.0)
                    .iter()
                    .for_each(|param| self.names(param.typ, out));
                self.names(arrow.1, out);
            }
            CoreTypeDesc::Ptyp_tuple(list) => {
                arena
                    .type_list(*list)
                    .iter()
                    .for_each(|&at| self.names(at, out));
            }
            CoreTypeDesc::Ptyp_constr((lid, list)) => {
                out.extend(self.components(arena.get_longident(lid.txt)));
                arena
                    .type_list(*list)
                    .iter()
                    .for_each(|&at| self.names(at, out));
            }
            CoreTypeDesc::Ptyp_alias(alias) => self.names(alias.0, out),
            CoreTypeDesc::Ptyp_poly(poly) => self.names(poly.1, out),
            CoreTypeDesc::Ptyp_object(object) => {
                for field in &object.0 {
                    match field {
                        ObjectField::Otag(_, _, at) | ObjectField::Oinherit(at) => {
                            self.names(*at, out);
                        }
                    }
                }
            }
            CoreTypeDesc::Ptyp_variant(variant) => {
                for field in &variant.0 {
                    match field {
                        RowField::Rtag(_, _, _, groups) => {
                            groups
                                .iter()
                                .flat_map(|group| &group.txt)
                                .for_each(|&at| self.names(at, out));
                        }
                        RowField::Rinherit(at) => self.names(*at, out),
                    }
                }
            }
        }
    }

    fn paths_of(&self, declarations: &[TypeDeclaration]) -> Vec<Vec<String>> {
        let mut out = Vec::new();
        let labels = |labels: &[LabelDeclaration], out: &mut Vec<Vec<String>>| {
            labels
                .iter()
                .for_each(|label| self.names(label.pld_type, out));
        };
        for declaration in declarations {
            if let Some(at) = declaration.ptype_manifest {
                self.names(at, &mut out);
            }
            match &declaration.ptype_kind {
                TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
                TypeKind::Ptype_record(fields) => labels(fields, &mut out),
                TypeKind::Ptype_variant(constructors) => {
                    for constructor in constructors {
                        match &constructor.pcd_args {
                            ConstructorArguments::Pcstr_tuple(arguments) => {
                                arguments.iter().for_each(|&at| self.names(at, &mut out));
                            }
                            ConstructorArguments::Pcstr_record(fields) => labels(fields, &mut out),
                        }
                        if let Some(at) = constructor.pcd_res {
                            self.names(at, &mut out);
                        }
                    }
                }
            }
        }
        out
    }

    /// What the walk of a unit keeps of the group at `first`, for the aliases of its module.
    fn own_group(&mut self, first: u32) {
        let Worker { c, decls, st, .. } = &mut self.side.worker;
        let own = &mut st.foreign.own;
        for type_index in decls.group_rows..first {
            own.fixed(type_index, decls.rows[type_index as usize].members);
        }
        own.group(decls.group_rows, self.module);
        if self.prefix.is_empty() {
            return;
        }
        for type_index in first..first + decls.group_len {
            let row = decls.rows[type_index as usize];
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            own.body(c, type_index, &decls.params[params], row.manifest);
        }
    }

    fn type_group(&mut self, recursive: bool, group: &[TypeDeclaration]) -> Result<(), Ended> {
        let number = self.group;
        self.group += 1;
        let own: Vec<String> = group
            .iter()
            .map(|decl| self.text(decl.ptype_name.txt))
            .collect();
        if self.stopped.contains_key(&number) {
            own.iter().for_each(|name| self.mark(false, name));
            return Ok(());
        }
        let stop = |why| Err(Ended::Again(Again(number, why)));
        let paths = self.paths_of(group);
        let own_name = |path: &[String]| recursive && path.len() == 1 && own.contains(&path[0]);
        let paths: Vec<_> = paths.into_iter().filter(|path| !own_name(path)).collect();
        if paths
            .iter()
            .any(|path| self.unbuilt.contains(&(path.len() > 1, path[0].clone())))
        {
            return stop(Err(Passed::Context));
        }
        // What R5a-2a declined: more than one component, or another unit's.
        let mut newly = false;
        for path in &paths {
            let key = Key::new(self.name(&path[0]), Namespace::Type);
            let found = self.side.scopes.find(key);
            newly |= path.len() > 1
                || found.is_some_and(|found| matches!(found.item.kind(), ResolvedKind::Import(_)));
        }
        let (decls, mut annot) = self.side.parts(self.arena);
        let result = scan_group(self.arena, group)
            .map_err(Stop::Declined)
            .and_then(|()| decls.check_group(&mut annot, recursive, group));
        match result {
            Ok(()) => {}
            Err(Stop::Declined(reason)) => return stop(Ok(reason)),
            Err(Stop::General) => unreachable!("no derived item"),
            Err(Stop::Error) => {
                // A name something passed over brings, below a module.
                let passed = self.side.st.unbound.is_some_and(|unbound| {
                    let at = unbound.error.component as usize;
                    self.unknown
                        || paths
                            .iter()
                            .any(|path| path.get(at).is_some_and(|name| self.ever.contains(name)))
                });
                if passed {
                    return stop(Err(Passed::Context));
                }
                let unbound = self.side.st.unbound;
                return Err(Ended::Refused(format!(
                    "{}{own:?}: {unbound:?}",
                    self.prefix
                )));
            }
        }
        let first = self.side.decls.group;
        self.own_group(first);
        let mut texts = Vec::new();
        for (at, name) in own.iter().enumerate() {
            let index = first + at as u32;
            self.side.own_paths.resize(index as usize, String::new());
            self.side.own_paths.push(format!("{}{name}", self.prefix));
        }
        for (at, name) in own.iter().enumerate() {
            let word = match (at, recursive) {
                (0, true) => "TrecFirst",
                (0, false) => "TrecNot",
                _ => "TrecNext",
            };
            let mut text = String::new();
            self.side.declaration(&mut text, first + at as u32, word);
            texts.push((format!("{}{name}", self.prefix), text));
            self.unbuilt.remove(&(false, name.clone()));
        }
        self.judged.push((texts, newly));
        Ok(())
    }
}

/// A corpus: what its units are compiled with and what was compiled.
pub(crate) struct Corpus {
    registry: ModuleRegistry,
    side: NewSide,
}

impl Corpus {
    pub fn new() -> Corpus {
        Corpus {
            registry: ModuleRegistry::new(),
            side: NewSide::new(),
        }
    }

    /// Judge every file below `directories`, which name each other and the
    /// units compiled before.
    pub fn judge(&mut self, directories: &[&Path], options: &CompilerOptions) -> Counts {
        let mut units = BTreeMap::new();
        for directory in directories {
            units_below(directory, &mut units);
        }
        let mut counts = Counts::default();
        for name in in_order(&units) {
            let unit = &units[&name];
            // What an opened unit reads itself is compiled without the open.
            let mut options = options.clone();
            let known = &self.side.units.list;
            options
                .open_modules
                .retain(|open| known.iter().any(|(unit, _)| unit == open));
            let options = &options;
            let mut published = None;
            if let Some(text) = &unit.interface {
                let file = format!("{name}.resi");
                let result = typecheck_interface_source_in_process(
                    text,
                    &file,
                    &name,
                    options,
                    &self.registry,
                );
                published = self.file(
                    &mut counts,
                    &name,
                    text,
                    false,
                    options,
                    result.map(|result| result.pers_struct),
                );
            }
            if let Some(text) = &unit.implementation {
                let file = format!("{name}.res");
                let result = compile_source_in_process(
                    text,
                    &file,
                    &name,
                    options,
                    &self.registry,
                    false,
                    None,
                );
                let own = self.file(
                    &mut counts,
                    &name,
                    text,
                    true,
                    options,
                    result.map(|result| result.pers_struct),
                );
                if unit.interface.is_none() {
                    published = own;
                }
            }
            let Some(published) = published else { continue };
            let segment = super::r4_tests::segment_of(&name, &published);
            self.side.units.list.push((name.clone(), segment));
            let info = InMemoryModuleInfo::new(
                format!("{name}.res").into(),
                true,
                Default::default(),
                false,
            );
            self.registry.register_module_arc(&name, published, info);
        }
        counts
    }

    fn file(
        &mut self,
        counts: &mut Counts,
        name: &str,
        text: &str,
        implementation: bool,
        options: &CompilerOptions,
        published: anyhow::Result<Option<Arc<PortablePersStruct>>>,
    ) -> Option<Arc<PortablePersStruct>> {
        let published = match published {
            Ok(published) => published?,
            Err(error) => {
                println!("{name} is refused: {error}");
                counts.refused_files += 1;
                return None;
            }
        };
        counts.files += 1;
        let ctx = TypeContext::new(Arc::new(IdGenerator::new()));
        let old = internalize_pers_struct(published.clone(), &ctx);
        let canonical =
            crate::types::canonical_sig::canonical_signature(&ctx, name, &old.ps_sig, None, None);
        let old = declarations(&without_positions(&stage_text(
            &canonical,
            Stage::Properties,
        )));
        let mut parser = Parser::new(name, text);
        let (structure, signature) = if implementation {
            (module::parse_structure(&mut parser), Vec::new())
        } else {
            (Vec::new(), module::parse_signature(&mut parser))
        };
        // What the driver gives the checker: the tree after the built-in
        // mapper, which rewrites `@this` and takes `@deriving` out.
        let mut arena = parser.into_arena();
        let structure = ppx::rewrite_structure(&structure, &mut arena, true).ok();
        let signature = ppx::rewrite_signature(&signature, &mut arena, true).ok();
        let (structure, signature) = structure.zip(signature).expect("today's checker took it");
        let mut stopped = BTreeMap::new();
        let (judged, groups) = loop {
            self.side.scopes.enter();
            let opened = if options.nopervasives {
                &[][..]
            } else {
                &["Pervasives", "Stdlib"]
            };
            let opened = opened
                .iter()
                .copied()
                .chain(options.open_modules.iter().map(String::as_str));
            for module in opened.filter(|module| *module != name) {
                self.side.open(module);
            }
            self.side.scopes.enter();
            let module = self.side.st.foreign.own.enter(NONE);
            let mut walk = Walk {
                side: &mut self.side,
                arena: &arena,
                stopped: &stopped,
                group: 0,
                unbuilt: BTreeSet::new(),
                // The type of a component's props, which the compiler writes.
                ever: BTreeSet::from(["props".to_string()]),
                unknown: false,
                prefix: String::new(),
                module,
                judged: Vec::new(),
            };
            let ended = walk
                .structure(&structure)
                .and_then(|()| walk.signature(&signature));
            let (judged, groups) = (std::mem::take(&mut walk.judged), walk.group);
            self.side.reset();
            self.side.own_paths.clear();
            match ended {
                Ok(()) => break (judged, groups),
                Err(Ended::Again(Again(group, why))) => {
                    stopped.insert(group, why);
                }
                Err(Ended::Refused(what)) => {
                    // The groups after it are not judged: a difference ends
                    // the corpus's test.
                    counts.different.push(format!("{name}: refused {what}"));
                    break (judged, groups);
                }
            }
        };
        counts.groups += groups;
        for why in stopped.values() {
            match why {
                Ok(reason) => *counts.declined.entry(format!("{reason:?}")).or_default() += 1,
                Err(why) => *counts.passed.entry(*why).or_default() += 1,
            }
        }
        // `@@config({no_export: true})`: the unit publishes nothing.
        let nothing_published = implementation && text.contains("@@config({no_export");
        // The last declaration of a path is the one published.
        let mut last = BTreeMap::new();
        for (at, (texts, _)) in judged.iter().enumerate() {
            last.extend(texts.iter().map(|(path, _)| (path.clone(), at)));
        }
        for (at, (texts, newly)) in judged.iter().enumerate() {
            let hidden = nothing_published || texts.iter().any(|(path, _)| last[path] != at);
            let mut same = true;
            let published = texts
                .iter()
                .filter(|(path, _)| !nothing_published && last[path] == at);
            for (path, text) in published {
                // What a publication adds to the declaration, last: the other inline
                // records of the group (`members_compile_as_todays` compares those).
                let old_text = old.get(path).map(|old| {
                    let end = old
                        .find("\n  inlined record ")
                        .map_or(old.len(), |at| at + 1);
                    &old[..end]
                });
                if old_text != Some(text.as_str()) {
                    if old
                        .get(path)
                        .is_some_and(|old| unshared(old) == unshared(text))
                    {
                        counts.shared_otherwise.push(format!("{name}: {path}"));
                        continue;
                    }
                    same = false;
                    let old = old_text.unwrap_or("nothing");
                    counts
                        .different
                        .push(format!("{name}: {path}\ntoday {old}new   {text}"));
                }
            }
            match (same, hidden) {
                (false, _) => continue,
                (true, true) => counts.verdict_only += 1,
                (true, false) => counts.same += 1,
            }
            counts.newly += u32::from(*newly);
        }
        Some(published)
    }
}

pub(super) fn repository() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

fn runtime(corpus: &mut Corpus) -> Counts {
    // `Both`: every file goes through `Worker::check_unit` in the driver too,
    // and one whose verdict differs from today's does not compile.
    let options = CompilerOptions {
        checker: CheckerChoice::Both,
        check_only: true,
        nopervasives: true,
        open_modules: vec!["Pervasives".to_string()],
        experimental_let_unwrap: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    corpus.judge(
        &[&repository().join("packages/@rescript/runtime")],
        &options,
    )
}

fn tests(corpus: &mut Corpus) -> Counts {
    // `Both`: every file goes through `Worker::check_unit` in the driver too,
    // and one whose verdict differs from today's does not compile.
    let options = CompilerOptions {
        checker: CheckerChoice::Both,
        check_only: true,
        warning_specs: vec!["-a".to_string()],
        ..Default::default()
    };
    let react = CompilerOptions {
        jsx_version: Some(4),
        jsx_module: None,
        ..options.clone()
    };
    corpus.judge(
        &[&repository().join("tests/dependencies/rescript-react/src")],
        &react,
    );
    corpus.judge(&[&repository().join("tests/tests/src")], &options)
}

/// Every group of the two corpora is judged alike, or counted by why it is
/// not judged. The counts at the time of writing are in CHECKER_REWRITE
/// 10.18; a floor and not a number, because sources are added.
#[test]
fn the_declarations_of_the_real_sources_agree() {
    let judge = || {
        let mut corpus = Corpus::new();
        // The unit refused is a test of its interface, which is not read here
        // when the implementation is compiled.
        for (what, counts, refused, floor) in [
            ("runtime", runtime(&mut corpus), 0, 340),
            ("tests", tests(&mut corpus), 1, 520),
        ] {
            println!("{what}: {counts:?}");
            assert!(
                counts.different.is_empty(),
                "{what}: {}",
                counts.different.join("\n")
            );
            // What two constructors spread is one node on today's side, and has a copy in
            // each here.
            let mut otherwise = counts.shared_otherwise.iter();
            assert!(
                otherwise.all(|name| name.contains("Record_type_spread: ")),
                "{what}: {:?}",
                counts.shared_otherwise
            );
            assert_eq!(counts.refused_files, refused, "{what}");
            let judged = counts.same + counts.verdict_only;
            let passed = counts.passed.values().sum::<u32>();
            let declined = counts.declined.values().sum::<u32>();
            assert_eq!(judged + passed + declined, counts.groups, "{what}");
            assert!(judged >= floor && counts.newly >= 15, "{what}");
        }
    };
    // Today's checker recurses in the depth of an expression.
    let thread = std::thread::Builder::new().stack_size(256 << 20);
    thread.spawn(judge).unwrap().join().unwrap();
}
