//! The values of a unit, those of its modules too, with their types as text, and the
//! same of what today's checker publishes.
//!
//! `RESCRIPT_CHECKER=both` compares by them a unit that has a module of its own, which
//! `Checked::publish` refuses, and the tests every unit. To be removed: once
//! `publication::publish_unit` writes the modules of a unit (CHECKER_REWRITE.md 10.28,
//! decision 302) `bridge::from_old::check_published` compares all of it, and
//! [`values_of_unit`], [`values_of_segment`] and `Compared::values` go. The printer
//! is then the tests' alone, and [`Compared::warnings`] stays.
//!
//! The printer recurses with the depth of a type and searches the nodes it met one
//! by one. No build but one of `both` runs it.

use super::Declined;
use super::canonical::exact_signature;
use super::decl::{Decls, EXN, PREDEFINED, ROW_OF};
use super::foreign::ForeignType;
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::report::Reported;
use super::rows::{cell_mutable, cell_repr, field_repr, field_types};
use super::scope::{BinderKind, HIDDEN, Key, Scopes, TableId};
use super::segment::{EXTENDED, ExportKind, ExtraDescriptor, ModuleTypeRow, RowFieldKind, Segment};
use super::unify::Checker;
use super::unit::{Checked, Worker};
use super::walk::typetexp::AnnotState;
use crate::diagnostics::Warning;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::types::typecore::TypeCoreWarning;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

/// What `both` compares of an accepted unit besides its segment.
pub struct Compared {
    /// [`values_of_unit`] of one that publishes nothing.
    pub values: Option<String>,
    /// `Checked::report`; `Err` when the text of one is not built.
    pub warnings: Result<Vec<Reported>, Declined>,
}

impl Compared {
    /// The warnings of the type checker are `today`'s, in the same order, with place,
    /// text and whether each is an error. Not compared where the new checker does not
    /// build a text; without locations no place is. O(the texts).
    pub fn warnings_agree(
        &self,
        arena: &ParseArena,
        filename: &str,
        today: &[TypeCoreWarning],
    ) -> Result<(), String> {
        let Ok(new) = &self.warnings else {
            log::debug!(target: "rescript_checker", "tc-warnings-unread {filename}");
            return Ok(());
        };
        let line = |loc: u32, error: bool, warning: &Warning| {
            let place = match arena.stores_locations() && loc != NONE && !LocIdx(loc).is_none() {
                true => {
                    let loc = LocIdx(loc);
                    let (start, end) = (arena.loc_start(loc), arena.loc_end(loc));
                    format!("{}-{}", start.cnum, end.cnum)
                }
                false => String::new(),
            };
            WarningRow {
                missing_case: warning.number() == 8,
                text: format!("{error} {warning:?}"),
                place,
            }
        };
        let today = today
            .iter()
            .map(|row| line(row.loc.0, row.is_error, &row.warning))
            .collect::<Vec<_>>();
        let new = new
            .iter()
            .map(|row| {
                let mut line = line(row.loc, row.error, &row.warning);
                if let Some(elsewhere) = row.elsewhere {
                    let offsets = elsewhere.offsets.filter(|_| arena.stores_locations());
                    line.place = offsets.map_or_else(String::new, |[start, end]| format!("{start}-{end}"));
                }
                line
            })
            .collect::<Vec<_>>();
        let further = compare_rows(&today, &new).map_err(|difference| {
            format!("{filename}: the warnings of the new checker differ, {difference}")
        })?;
        if further > 0 {
            log::debug!(target: "rescript_checker", "tc-further-text {filename} {further}");
        }
        log::debug!(target: "rescript_checker", "tc-warnings-compared {filename} {}", new.len());
        Ok(())
    }
}

/// A warning as it is compared.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct WarningRow {
    /// Nothing when it is not known.
    pub place: String,
    /// It has number 8.
    pub missing_case: bool,
    pub text: String,
}

/// The warnings of both checkers are the same in the same order, but for what the second
/// typing of an operand repeats in today's (CHECKER_DEPARTURES.md, W-1): a row equal to an
/// earlier one counts once, on both sides, and a further text of warning 8 at a known
/// place, which the new checker does not have, is let through. Answers how many were.
/// The new checker may not say a row more often than today's does. O(the texts).
pub(super) fn compare_rows(today: &[WarningRow], new: &[WarningRow]) -> Result<usize, String> {
    // Each row once, and how often it is there.
    fn once(rows: &[WarningRow]) -> (Vec<&WarningRow>, HashMap<&WarningRow, usize>) {
        let (mut first, mut count) = (Vec::new(), HashMap::new());
        for row in rows {
            let times = count.entry(row).or_insert(0);
            if *times == 0 {
                first.push(row);
            }
            *times += 1;
        }
        (first, count)
    }
    let differ = |why: &str| Err(format!("{why}\nold: {today:#?}\nnew: {new:#?}"));
    let ((mut old_rows, old_times), (new_rows, new_times)) = (once(today), once(new));
    if new_times
        .iter()
        .any(|(row, times)| old_times.get(row).is_some_and(|old| times > old))
    {
        return differ("one is said more often");
    }
    let mut missing = HashSet::new();
    let before = old_rows.len();
    old_rows.retain(|row| {
        let known = row.missing_case && !row.place.is_empty();
        !known || missing.insert(&row.place) || new_times.contains_key(row)
    });
    if old_rows != new_rows {
        return differ("a row is not the same");
    }
    Ok(before - old_rows.len())
}

impl Checked<'_> {
    /// [`values_of_unit`] of the unit held.
    pub fn values(&mut self) -> String {
        values_of_unit(self.worker())
    }
}

/// The values the unit in `worker` exports, a line `value M.x: type` each and sorted;
/// the unit's scope is still open. The path of a type of the unit has `^` before it, as in
/// `exact_signature`. Cost: 1 step a member, and the types as they are printed.
pub(super) fn values_of_unit(worker: &mut Worker) -> String {
    let scopes = &worker.scopes;
    let (mut types, mut modules, mut values) = (Vec::new(), Vec::new(), Vec::new());
    let mut open: Vec<(TableId, String, bool)> = Vec::new();
    let mut member = |binder: u32, prefix: &str, shown: bool, open: &mut Vec<_>| {
        let at = binder as usize;
        let payload = scopes.binders.payload[at];
        let name = scopes.names.text(Key(scopes.binders.key[at]).name());
        // What a `%%private` module has is no item of the unit, but a type can show.
        let shown = shown && scopes.binders.used[at] & HIDDEN == 0;
        let mark = if shown && prefix.is_empty() { "^" } else { "" };
        let path = format!("{mark}{prefix}{name}");
        match scopes.binders.kind[at] {
            BinderKind::Type => {
                let at = payload as usize;
                if types.len() <= at {
                    types.resize(at + 1, String::new());
                }
                types[at] = path;
            }
            BinderKind::Module | BinderKind::ModuleAlias => {
                if scopes.binders.kind[at] == BinderKind::Module && payload != NONE {
                    open.push((TableId(payload), format!("{path}."), shown));
                }
                modules.push((binder, path));
            }
            BinderKind::Let
            | BinderKind::Variable
            | BinderKind::Alias
            | BinderKind::External
            | BinderKind::RelativeExternal
                if shown =>
            {
                values.push((path, payload));
            }
            _ => {}
        }
    };
    for &binder in &scopes.log[scopes.frozen.log as usize..] {
        let key = scopes.binders.key[binder as usize];
        if scopes.heads[key as usize] == binder {
            member(binder, "", true, &mut open);
        }
    }
    while let Some((TableId(table), prefix, shown)) = open.pop() {
        let row = scopes.tables[table as usize];
        for at in row.first..row.first + row.len {
            let binder = scopes.members[at as usize].target;
            member(binder, &prefix, shown, &mut open);
        }
    }
    let mut lines = Vec::with_capacity(values.len());
    for (path, scheme) in values {
        let ty = worker.w.schemes[scheme as usize].ty;
        let text = Printer::new(worker, &types, &modules).print(&[ty], Nodes::Value);
        lines.push(format!(
            "value {}: {}",
            path.trim_start_matches('^'),
            text[0]
        ));
    }
    lines.sort();
    lines.join("\n")
}

/// The same of a segment.
pub fn values_of_segment(segment: &Segment) -> String {
    nested_values(&exact_signature(segment))
}

/// The lines of the values in the text of a signature, sorted, with the path of the
/// module each stands in; not those of a module type or of a functor. O(the text).
pub(super) fn nested_values(signature: &str) -> String {
    let items = signature
        .split_once("== items\n")
        .map_or(signature, |(_, items)| items);
    // The items the line stands in: how far each is indented, and the path of a module.
    let mut around: Vec<(usize, Option<String>)> = Vec::new();
    let mut lines = Vec::new();
    for line in items.lines().take_while(|line| !line.starts_with("== ")) {
        let item = line.trim_start_matches(' ');
        let indent = line.len() - item.len();
        while around.last().is_some_and(|(outer, _)| *outer >= indent) {
            around.pop();
        }
        let prefix = match around.last() {
            None => Some(""),
            Some((_, path)) => path.as_deref(),
        };
        let word = item.split(' ').next().unwrap_or_default();
        let inside = match (word, prefix) {
            ("value", Some(prefix)) => {
                lines.push(format!("value {prefix}{}", &item["value ".len()..]));
                None
            }
            ("module", Some(prefix)) => {
                let name = &item["module ".len()..];
                // Its status stands after it.
                let name = name.rsplit_once(' ').map_or(name, |(name, _)| name);
                Some(format!("{prefix}{name}."))
            }
            ("sig" | "alias" | "ident", _) => continue,
            _ => None,
        };
        around.push((indent, inside));
    }
    lines.sort();
    lines.join("\n")
}

/// Whose nodes [`Printer::print`] prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Nodes {
    /// A declaration's own: every one is generic, and a variable's name is
    /// printed.
    Declaration,
    /// A value's own: a part that a later item gave its type is not generic.
    Value,
    /// An instance: no name is printed.
    Instance,
}

/// Prints types of the unit in a worker.
pub(super) struct Printer<'a> {
    c: &'a mut Checker,
    scopes: &'a Scopes,
    decls: &'a Decls,
    st: &'a AnnotState,
    /// By type index, of a declaration of the unit: its path. A type without one is
    /// printed by its name.
    types: &'a [String],
    /// The path of each module of the unit, by binder.
    modules: &'a [(u32, String)],
}

impl<'a> Printer<'a> {
    pub(super) fn new(
        worker: &'a mut Worker,
        types: &'a [String],
        modules: &'a [(u32, String)],
    ) -> Printer<'a> {
        let Worker {
            c,
            scopes,
            decls,
            st,
            ..
        } = worker;
        Printer {
            c,
            scopes,
            decls,
            st,
            types,
            modules,
        }
    }

    /// The types of a declaration as text, nodes and variables numbered in
    /// the order first met.
    pub(super) fn print(&mut self, types: &[Ty], nodes: Nodes) -> Vec<String> {
        let mut seen = (Vec::new(), Vec::new());
        types
            .iter()
            .map(|&ty| {
                let mut out = String::new();
                self.write_type(&mut out, ty, nodes, &mut seen);
                out
            })
            .collect()
    }

    /// `Canonical::write_type` for the nodes an annotation of R5a makes.
    fn write_type(
        &mut self,
        out: &mut String,
        ty: Ty,
        nodes: Nodes,
        seen: &mut (Vec<Ty>, Vec<Ty>),
    ) {
        let ty = self.c.g.repr(ty);
        let node = self.c.g.nodes[ty.0 as usize];
        if nodes == Nodes::Declaration {
            assert_eq!(node.level, GENERIC, "a declaration is generalized");
        }
        let extra = (node.head & EXTENDED != 0).then(|| self.c.extras.descriptors[node.a as usize]);
        let univar = match extra {
            Some(ExtraDescriptor::Univar(name)) => Some(name),
            _ => None,
        };
        let numbers = if node.tag() == VAR || univar.is_some() {
            &mut seen.0
        } else {
            &mut seen.1
        };
        let known = numbers.iter().position(|&other| other == ty);
        let number = known.unwrap_or(numbers.len());
        if known.is_none() {
            numbers.push(ty);
        }
        if node.tag() == VAR {
            let _ = write!(out, "'{number}");
            if nodes != Nodes::Instance && node.a != NONE {
                let _ = write!(out, ":{}", self.scopes.names.text(Name(node.a)));
            }
            return;
        }
        if let Some(name) = univar {
            let _ = write!(out, "!{number}");
            if nodes != Nodes::Instance && name != NONE {
                let _ = write!(out, ":{}", self.scopes.names.text(Name(name)));
            }
            return;
        }
        if known.is_some() {
            let _ = write!(out, "@{number}");
            return;
        }
        let _ = write!(out, "&{number}(");
        // A row that ends in `t#row` is `t` to a reader of the unit
        // (compiler/ml/ctype.ml:4323-4329).
        if extra.is_some()
            && let Some(end) = self.c.row_rest(ty)
            && let end = self.c.g.nodes[end.0 as usize]
            && end.tag() == CONSTR
        {
            let own = self.decls.row_of(end.a);
            let owner = match own.flags & ROW_OF {
                0 => self.c.types.row_owner(end.a),
                _ => own.members,
            };
            self.write_name(out, owner);
            for at in 0..end.arity() {
                out.push_str(if at == 0 { "<" } else { ", " });
                let argument = self.c.g.lists[(end.b + 1 + at) as usize];
                self.write_type(out, argument, nodes, seen);
            }
            out.push_str(if end.arity() == 0 { ")" } else { ">)" });
            return;
        }
        let (open, close, first) = match node.tag() {
            CONSTR => {
                self.write_name(out, node.a);
                if node.arity() == 0 {
                    ("", "", node.b + 1)
                } else {
                    ("<", ">", node.b + 1)
                }
            }
            TUPLE if extra.is_some_and(|extra| extra != ExtraDescriptor::Poly) => {
                self.write_extra(out, node, extra.unwrap(), nodes, seen);
                out.push(')');
                return;
            }
            TUPLE if extra.is_some() => {
                out.push_str("poly[");
                for at in 1..node.arity() {
                    out.push_str(if at == 1 { "" } else { ", " });
                    let bound = self.c.g.lists[(node.b + at) as usize];
                    self.write_type(out, bound, nodes, seen);
                }
                out.push_str("] ");
                self.write_type(out, self.c.g.lists[node.b as usize], nodes, seen);
                out.push(')');
                return;
            }
            TUPLE => ("tuple(", ")", node.b),
            ARROW => {
                out.push('(');
                for at in 0..node.arity() {
                    out.push_str(if at == 0 { "" } else { ", " });
                    let param = self.c.g.params[(node.b + at) as usize];
                    if param.label != NONE {
                        out.push(if param.label & 1 != 0 { '?' } else { '~' });
                        out.push_str(self.scopes.names.text(Name(param.label >> 1)));
                        out.push(':');
                    }
                    self.write_type(out, param.ty, nodes, seen);
                }
                out.push_str(") => ");
                self.write_type(out, Ty(node.a), nodes, seen);
                out.push(')');
                return;
            }
            other => panic!("a node R5a does not make: tag {other}"),
        };
        out.push_str(open);
        for at in 0..node.arity() {
            out.push_str(if at == 0 { "" } else { ", " });
            let child = self.c.g.lists[(first + at) as usize];
            self.write_type(out, child, nodes, seen);
        }
        out.push_str(close);
        out.push(')');
    }

    /// The path of a type.
    fn write_name(&self, out: &mut String, type_index: u32) {
        match PREDEFINED.get(type_index as usize) {
            Some(declared) => out.push_str(declared.name),
            None if foreign_row(self.st, type_index).is_some()
                || self.st.foreign.own.row(type_index).is_some() =>
            {
                out.push_str(&foreign_path(
                    self.scopes,
                    self.decls,
                    self.st,
                    self.modules,
                    type_index,
                ));
            }
            None => match self.types.get(type_index as usize) {
                Some(path) if !path.is_empty() => out.push_str(path),
                _ => {
                    if let Some(member) = self.decls.constructor_of(type_index) {
                        let owner = self.decls.place_of(&self.c.g, member).0;
                        if owner != EXN {
                            self.write_name(out, owner);
                            out.push('.');
                        }
                    }
                    out.push_str(self.scopes.names.text(self.decls.row_of(type_index).name))
                }
            },
        }
    }

    /// The fields of an object by name, in new nodes behind the first one, as in a
    /// published type (`normalize_type`, compiler/ml/ctype.ml:4366-4373).
    fn sort_fields(&mut self, fields: Ty) {
        let first = self.c.g.repr(fields);
        let (mut rest, mut nodes) = (first, Vec::new());
        loop {
            let node = self.c.g.nodes[rest.0 as usize];
            let extra =
                (node.head & EXTENDED != 0).then(|| self.c.extras.descriptors[node.a as usize]);
            let Some(ExtraDescriptor::Field { name, .. }) = extra else {
                break;
            };
            nodes.push((self.scopes.names.text(Name(name)).to_string(), node));
            rest = self.c.g.lists[node.b as usize + 1];
            rest = self.c.g.repr(rest);
        }
        nodes.sort_by(|left, right| left.0.cmp(&right.0));
        for (at, (_, node)) in nodes.into_iter().enumerate().rev() {
            let b = self.c.g.lists.len() as u32;
            let ty = self.c.g.lists[node.b as usize];
            self.c.g.lists.extend_from_slice(&[ty, rest]);
            let node = Node { b, ..node };
            match at {
                0 => self.c.g.nodes[first.0 as usize] = node,
                _ => rest = self.c.g.push(node),
            }
        }
    }

    /// `Canonical::write_type` for an object, its fields and a variant.
    fn write_extra(
        &mut self,
        out: &mut String,
        node: Node,
        extra: ExtraDescriptor,
        nodes: Nodes,
        seen: &mut (Vec<Ty>, Vec<Ty>),
    ) {
        let slot = |side: &Printer<'_>, at: u32| side.c.g.lists[(node.b + at) as usize];
        match extra {
            ExtraDescriptor::Nil => out.push_str("nil"),
            ExtraDescriptor::Object => {
                out.push_str("object{");
                let fields = slot(self, 0);
                self.sort_fields(fields);
                self.write_type(out, fields, nodes, seen);
                out.push('}');
            }
            ExtraDescriptor::Field { name, mutability } => {
                let cell = cell_repr(&self.c.g, Ty(mutability));
                let mutable = if cell_mutable(&self.c.g, cell) {
                    "Mutable"
                } else {
                    "Immutable"
                };
                let _ = write!(out, "{}[{mutable}]: ", self.scopes.names.text(Name(name)));
                self.write_type(out, slot(self, 0), nodes, seen);
                out.push_str("; ");
                self.write_type(out, slot(self, 1), nodes, seen);
            }
            ExtraDescriptor::Variant(row) => {
                // `row_repr`: the tags of every variant `more` leads to, and what
                // the last of them says. By name and without the absent ones, as
                // a published type has them (`normalize_type`,
                // compiler/ml/ctype.ml:4333-4365).
                let (mut node, mut row) = (node, self.c.extras.variants[row as usize]);
                let slot = |side: &Printer<'_>, node: Node, at: u32| {
                    side.c.g.lists[(node.b + at) as usize]
                };
                let mut tags = Vec::new();
                loop {
                    for at in 0..row.fields.len {
                        let field = self.c.extras.row_fields[(row.fields.start + at) as usize];
                        let now = field_repr(&self.c.g, node.b, node.arity(), field);
                        if now.kind != RowFieldKind::Absent {
                            let name = self.scopes.names.text(Name(field.name)).to_string();
                            tags.push((name, node, field, now));
                        }
                    }
                    let more = slot(self, node, row.more);
                    let more = self.c.g.repr(more);
                    let next = self.c.g.nodes[more.0 as usize];
                    if next.head & EXTENDED == 0 {
                        break;
                    }
                    let ExtraDescriptor::Variant(at) = self.c.extras.descriptors[next.a as usize]
                    else {
                        break;
                    };
                    (node, row) = (next, self.c.extras.variants[at as usize]);
                }
                tags.sort_by(|left, right| left.0.cmp(&right.0));
                out.push_str("variant[");
                for (at, (name, node, field, now)) in tags.into_iter().enumerate() {
                    out.push_str(if at == 0 { "" } else { " | " });
                    let _ = write!(out, "#{name}");
                    let RowFieldKind::Either { constant, matched } = now.kind else {
                        if now.first.0 != NONE {
                            out.push('(');
                            self.write_type(out, now.first, nodes, seen);
                            out.push(')');
                        }
                        continue;
                    };
                    let _ = write!(out, " either constant={constant} matched={matched} (");
                    let mut types = Vec::new();
                    field_types(&self.c.g, node.b, node.arity(), field, &mut types);
                    let mut kept: Vec<Ty> = Vec::new();
                    for ty in types {
                        if !kept
                            .iter()
                            .any(|&before| self.c.equal(false, &[ty], &[before]))
                        {
                            kept.push(ty);
                        }
                    }
                    let types = kept;
                    for (at, ty) in types.into_iter().enumerate() {
                        out.push_str(if at == 0 { "" } else { ", " });
                        self.write_type(out, ty, nodes, seen);
                    }
                    out.push(')');
                }
                out.push_str("] more=");
                self.write_type(out, slot(self, node, row.more), nodes, seen);
                let _ = write!(out, " closed={} fixed={}", row.closed, row.fixed);
                if row.name != NONE {
                    out.push_str(" name=");
                    self.write_name(out, row.name);
                    out.push('<');
                    for at in 0..row.name_arguments.len {
                        out.push_str(if at == 0 { "" } else { ", " });
                        self.write_type(
                            out,
                            slot(self, node, row.name_arguments.start + at),
                            nodes,
                            seen,
                        );
                    }
                    out.push('>');
                }
            }
            other => panic!("no annotation makes {other:?}"),
        }
    }
}

/// The row of a type of another unit. One binary search.
fn foreign_row(st: &AnnotState, type_index: u32) -> Option<&ForeignType> {
    let rows = &st.foreign.rows;
    let row = rows.get(rows.partition_point(|row| row.type_index < type_index));
    row.filter(|row| row.type_index == type_index)
}

/// The path of a type of another unit, or of this one under an alias, as its row spells it. `modules` are the paths
/// of the modules of this unit, by binder; one without is its name.
pub(super) fn foreign_path(
    scopes: &Scopes,
    decls: &Decls,
    st: &AnnotState,
    modules: &[(u32, String)],
    type_index: u32,
) -> String {
    let mut out = String::new();
    if let Some(own) = st.foreign.own.row(type_index) {
        write_modules(&mut out, scopes, st, modules, own.instance);
        out.push('.');
        out.push_str(scopes.names.text(decls.row_of(own.declared).name));
        return out;
    }
    let row = foreign_row(st, type_index).expect("a type of another unit");
    let unit = &scopes.units[row.unit as usize];
    if row.instance == NONE {
        out.push_str(scopes.names.text(unit.name));
        write_declared(&mut out, &unit.segment, ExportKind::Type, row.declaration);
        return out;
    }
    write_modules(&mut out, scopes, st, modules, row.instance);
    write_item(&mut out, &unit.segment, ExportKind::Type, row.declaration);
    out
}

/// The path of the module of `instance`.
fn write_modules(
    out: &mut String,
    scopes: &Scopes,
    st: &AnnotState,
    modules: &[(u32, String)],
    instance: u32,
) {
    // The modules of the path, innermost first.
    let instances = &st.foreign.instances;
    let (mut chain, mut at) = (Vec::new(), instances.instances[instance as usize].module);
    while at != NONE {
        let module = instances.modules[at as usize];
        chain.push(module);
        at = module.parent;
    }
    for module in chain.into_iter().rev() {
        if module.unit == NONE {
            // Below an alias its name, else the path it has in the unit.
            if module.parent != NONE {
                let key = Key(scopes.binders.key[module.item as usize]);
                out.push('.');
                out.push_str(scopes.names.text(key.name()));
                continue;
            }
            let known = modules.iter().find(|known| known.0 == module.item);
            match known {
                Some((_, path)) => out.push_str(path),
                None => {
                    let key = Key(scopes.binders.key[module.item as usize]);
                    out.push_str(scopes.names.text(key.name()));
                }
            }
            continue;
        }
        let unit = &scopes.units[module.unit as usize];
        if module.parent == NONE {
            out.push_str(scopes.names.text(unit.name));
            write_declared(out, &unit.segment, ExportKind::Module, module.item);
        } else {
            write_item(out, &unit.segment, ExportKind::Module, module.item);
        }
    }
}

/// `.` and the path of an item in its published unit, found through the
/// export tables: the modules that declare it.
fn write_declared(out: &mut String, segment: &Segment, kind: ExportKind, payload: u32) {
    fn find(segment: &Segment, table: u32, wanted: (ExportKind, u32), path: &mut Vec<u32>) -> bool {
        let range = segment.children[table as usize];
        let items = &segment.items[range.start as usize..(range.start + range.len) as usize];
        items.iter().any(|item| {
            path.push(item.name);
            let found = (item.kind, item.payload) == wanted
                || item.kind == ExportKind::Module && {
                    let pools = &segment.signature;
                    let module_type = pools.modules[item.payload as usize].module_type;
                    match pools.module_types[module_type as usize] {
                        ModuleTypeRow::Signature(child) => find(segment, child, wanted, path),
                        _ => false,
                    }
                };
            if !found {
                path.pop();
            }
            found
        })
    }
    let mut path = Vec::new();
    assert!(
        find(segment, 0, (kind, payload), &mut path),
        "an exported item"
    );
    for name in path {
        out.push('.');
        out.push_str(segment.text(name));
    }
}

/// `.` and the name of an item of a published unit.
fn write_item(out: &mut String, segment: &Segment, kind: ExportKind, payload: u32) {
    let mut items = segment.items.iter();
    let item = items.find(|item| (item.kind, item.payload) == (kind, payload));
    out.push('.');
    out.push_str(segment.text(item.expect("an exported item").name));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_arena::LocIdx;

    #[test]
    fn values_are_found_in_modules_only() {
        let text = "== items\nvalue x: &0(int)\n  attr value y: 1\nmodule M TrecNot\n  sig\n    value x: &0(^M.t)\n    module N TrecNot\n      sig\n        value z: '0\n    module F TrecNot\n      functor X\n        sig\n          value no: &0(int)\nmodtype S\n  sig\n    value no: &0(int)\nvalue y: &0(int)\n== exports\nvalue no: 1";
        let found = nested_values(text);
        assert_eq!(
            found,
            "value M.N.z: '0\nvalue M.x: &0(^M.t)\nvalue x: &0(int)\nvalue y: &0(int)"
        );
    }

    /// Wrong bodies: no place, no text, no error, no order compared.
    #[test]
    fn a_warning_that_differs_is_found() {
        let (arena, _) = crate::tc::decl_oracle::parsed("let a = 1");
        let row = |loc, error, name: &str| Reported {
            loc,
            error,
            warning: Warning::UnusedOpen { name: name.into() },
            elsewhere: None,
        };
        let today = |rows: &[Reported]| -> Vec<TypeCoreWarning> {
            let row = |row: &Reported| TypeCoreWarning {
                loc: LocIdx(row.loc),
                warning: row.warning.clone(),
                is_error: row.error,
            };
            rows.iter().map(row).collect()
        };
        let place = (1..).find(|&loc| arena.loc_end(LocIdx(loc)).cnum > 0);
        let place = place.expect("a place");
        let rows = vec![row(place, false, "A"), row(NONE, true, "B")];
        let agree = |new: Vec<Reported>| {
            let compared = Compared {
                values: None,
                warnings: Ok(new),
            };
            let today = today(&[rows[0].clone(), row(0, true, "B")]);
            compared.warnings_agree(&arena, "Case.res", &today).is_ok()
        };
        assert!(agree(rows.clone()));
        for wrong in [
            vec![rows[0].clone()],
            vec![rows[1].clone(), rows[0].clone()],
            vec![row(NONE, false, "A"), rows[1].clone()],
            vec![row(place, true, "A"), rows[1].clone()],
            vec![row(place, false, "C"), rows[1].clone()],
        ] {
            assert!(!agree(wrong));
        }
    }

    /// What is let through, and nothing beside it.
    #[test]
    fn a_repeated_warning_counts_once() {
        let row = |place: &str, missing_case, text: &str| WarningRow {
            place: place.into(),
            missing_case,
            text: text.into(),
        };
        let (a, b) = (row("1-2", false, "a"), row("3-4", false, "b"));
        let (first, second) = (row("5-6", true, "| _"), row("5-6", true, "| #B"));
        let compare = |today: &[&WarningRow], new: &[&WarningRow]| {
            let rows = |rows: &[&WarningRow]| rows.iter().copied().cloned().collect::<Vec<_>>();
            compare_rows(&rows(today), &rows(new)).ok()
        };
        assert_eq!(compare(&[&a, &b, &a, &a], &[&a, &b]), Some(0));
        assert_eq!(compare(&[&a, &a], &[&a, &a]), Some(0));
        assert_eq!(compare(&[&first, &a, &second], &[&first, &a]), Some(1));
        assert_eq!(compare(&[&first, &second], &[&first, &second]), Some(0));
        // Said more often, another order, one missing, one too many.
        assert_eq!(compare(&[&a], &[&a, &a]), None);
        assert_eq!(compare(&[&a, &b, &a], &[&b, &a]), None);
        assert_eq!(compare(&[&a, &b, &a], &[&a]), None);
        assert_eq!(compare(&[&a], &[&a, &b]), None);
        // The second text alone, a further text at another place, at none, of another number.
        assert_eq!(compare(&[&first, &second], &[&second]), None);
        assert_eq!(
            compare(&[&first, &row("5-7", true, "| #B")], &[&first]),
            None
        );
        let nowhere = [row("", true, "| _"), row("", true, "| #B")];
        assert_eq!(compare(&[&nowhere[0], &nowhere[1]], &[&nowhere[0]]), None);
        let other = [row("5-6", false, "c"), row("5-6", false, "d")];
        assert_eq!(compare(&[&other[0], &other[1]], &[&other[0]]), None);
    }
}
