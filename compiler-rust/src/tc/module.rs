//! Modules of a unit (R5b-5, CHECKER_REWRITE.md 10.22, decisions 110 to 114):
//! what a structure binds and leaves, `module N = M`, and `open`. Everything
//! here is about names; the walk over the items is the caller's.

use super::name_table::Name;
use super::names::{ModuleShape, PathError, READ_WEAK};
use super::scope::{
    Binder, BinderKind, DEPRECATED, Found, HIDDEN, JsField, Key, NONE, Namespace, OPEN_OVERRIDE,
    POSITIVE, Resolved, Scopes, TableId, UnitSource,
};
use crate::js_ir::printer::convert_ident_cow;

/// A structure being walked: 8 bytes, from [`Scopes::enter_structure`] to
/// [`Scopes::leave_structure`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Structure {
    /// `Scopes::log_mark` before its first binding.
    pub log: u32,
    /// The first binder an item of it can have.
    pub first: u32,
}

/// How a module is bound: its place and what its attributes and its name ask
/// for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModuleItem {
    pub name: Name,
    pub loc: u32,
    /// Its own attributes have `@deprecated`, whose text the caller gives to
    /// [`Scopes::deprecate`].
    pub deprecated: bool,
    /// Its place is not ghost, so it is reported when nobody uses it.
    pub arm: bool,
    /// It is `%%private(..)`, which the front end makes a module and an `open!`
    /// of it (compiler/frontend/bs_builtin_ppx.ml:610-640).
    pub hidden: bool,
}

/// The names JavaScript gives the members of one structure after another.
#[derive(Default)]
pub struct JsNames {
    /// By [`Name`]: the number of the structure that last had it.
    seen: Vec<u32>,
    structure: u32,
}

impl Scopes {
    /// O(1): the scope of a structure's items.
    pub fn enter_structure(&mut self) -> Structure {
        let log = self.log_mark();
        self.enter();
        Structure {
            log,
            first: self.binders.len(),
        }
    }

    /// The type or module of `key` that `structure` has already, for
    /// `check_name` (compiler/ml/typemod.ml:612-645): asked before the item
    /// that declares it again is read. Only while the scope of the structure
    /// is the current one. An `open` declares nothing. 1 step.
    pub fn declared_in(&self, structure: Structure, key: Key) -> Option<Binder> {
        let head = self.head(key);
        (head != NONE && head >= structure.first).then_some(Binder(head))
    }

    /// The end of a structure: its members, and its scope left. 2 steps a
    /// binding, and the sort of the table.
    pub fn leave_structure(&mut self, structure: Structure) -> TableId {
        let table = self.seal(structure.log);
        self.leave();
        table
    }

    /// `module X = {..}`, whose members are `table`
    /// (`Env.enter_module_declaration`, compiler/ml/env.ml:1876-1892). 2 steps.
    pub fn bind_module(&mut self, item: ModuleItem, table: TableId) -> Binder {
        self.enter_module(item, BinderKind::Module, table.0)
    }

    /// `module N = M`, where `path` is `M` (compiler/ml/typemod.ml:1262-1277).
    /// The modules of the path are used and `N` stands for the last one; what
    /// that is is asked when a member of `N` is. `modules` is scratch. The cost
    /// of [`Scopes::lookup_path`] and [`Scopes::use_modules`], and 2 steps.
    ///
    /// Below `-no-alias-deps` a unit that is only given a name is not read: nothing is said of
    /// its deprecation, and a change of it is none of this unit (`check_pers_struct`,
    /// compiler/ml/env.ml:1136). It is read when a member of `N` is
    /// ([`Scopes::module_shape`]).
    pub fn bind_alias(
        &mut self,
        item: ModuleItem,
        path: &[Name],
        loc: u32,
        modules: &mut Vec<Found>,
        source: &mut dyn UnitSource,
    ) -> Result<Binder, PathError> {
        if self.transparent_modules
            && let &[name] = path
            && self.find(Key::new(name, Namespace::Module)).is_none()
            && let Some(unit) = self.unit_named(name, READ_WEAK, source)
        {
            let unit = Found {
                item: Resolved::unit(unit),
                layer: NONE,
            };
            modules.clear();
            modules.push(unit);
            return Ok(self.enter_module(item, BinderKind::ModuleAlias, unit.item.0));
        }
        let found = self.use_module(path, loc, modules, source)?;
        Ok(self.enter_module(item, BinderKind::ModuleAlias, found.item.0))
    }

    /// `module type S = {..}` with the items `items`, abstract for [`NONE`], or with `name`
    /// `module type T = S` where `items` is the [`Resolved`] of `S`
    /// (`Env.enter_modtype`). No one is told that nobody uses it. 2 steps.
    pub fn bind_module_type(&mut self, name: Name, loc: u32, is_name: bool, items: u32) -> Binder {
        let kind = match is_name {
            true => BinderKind::ModuleTypeName,
            false => BinderKind::ModuleType,
        };
        let key = Key::new(name, Namespace::ModuleType);
        let binder = self.binders.push(key, items, loc, kind);
        self.bind(binder);
        binder
    }

    /// The module `path` names, it and the modules before it used at `loc`
    /// (`Typetexp.lookup_module`). `modules` is left with all of them, in
    /// order. On `Err` those before the failing one are used, as OCaml reports
    /// a deprecated one before the error; `modules` has only these. `Err` too for a module
    /// inside of one of a named module type ([`Scopes::lookup_path`]), which the caller
    /// declines.
    pub fn use_module(
        &mut self,
        path: &[Name],
        loc: u32,
        modules: &mut Vec<Found>,
        source: &mut dyn UnitSource,
    ) -> Result<Found, PathError> {
        let found = self.lookup_path(Namespace::Module, path, modules, source);
        if let Ok(found) = found {
            modules.push(found);
        }
        self.use_modules(modules, &path[..modules.len()], loc);
        found
    }

    /// `open M` or `open! M` after [`Scopes::use_module`] (`open_signature`,
    /// compiler/ml/env.ml:2018-2048): what `M` is, and when it has members a
    /// layer of them. `modules` ends with `M`. `root` is `ForeignTypes::module_instance`'s. `report`
    /// says that the open is not `open!` and has a place. It can warn, now or
    /// later, when also one of 33, 44 and 45 is on.
    ///
    /// Answers the shape; a functor is not opened. Nor, yet, is a module whose type is
    /// a named module type, which the caller declines: OCaml opens it, also when that
    /// module type is abstract, and reports 33 for it.
    pub fn open_module(
        &mut self,
        modules: &[Found],
        loc: u32,
        root: u32,
        report: bool,
        source: &mut dyn UnitSource,
    ) -> Result<ModuleShape, PathError> {
        let (&found, before) = modules.split_last().expect("a path has a component");
        let shape = self.module_shape(found.item, source)?;
        if let ModuleShape::Structure(table) = shape {
            let report = report
                && [33, 44, 45]
                    .iter()
                    .any(|&number| self.warning_sets.on(number));
            let flags = if report { 0 } else { OPEN_OVERRIDE };
            let path = self.path_row(before, found);
            let open = self.open(table, loc, root, flags);
            self.opens[open as usize].path = path;
            if report {
                self.arm_open(open);
            }
        }
        Ok(shape)
    }

    /// What the unit exports is used: the members among what was bound since
    /// `from`, and those of its modules, however deep. OCaml marks them when it
    /// compares the signature of a unit with itself (compiler/ml/
    /// typemod.ml:1860; includemod.ml:61, 70, 403; includecore.ml:639, 716): a
    /// constructor and an exception as built. What an alias stands for is not
    /// looked into. Called at the end of the unit, before what was armed is asked; a
    /// value that a later one replaced is no member and stays unused, and so does
    /// what is `%%private`.
    ///
    /// Cost: 1 step a binding and a member, and [`Scopes::mark_type`] of each
    /// type.
    pub fn mark_exported(&mut self, from: u32) {
        let mut tables = Vec::new();
        for at in from as usize..self.log.len() {
            let binder = self.log[at];
            let key = self.binders.key[binder as usize] as usize;
            // Two constructors of one name are both members.
            let member =
                self.heads[key] == binder || self.binders.kind[binder as usize].is_constructor();
            if member && self.binders.used[binder as usize] & HIDDEN == 0 {
                self.mark_member(Binder(binder), &mut tables);
            }
        }
        while let Some(TableId(table)) = tables.pop() {
            let row = self.tables[table as usize];
            for at in row.first..row.first + row.len {
                self.mark_member(Binder(self.members[at as usize].target), &mut tables);
            }
        }
    }

    /// One member of [`Scopes::mark_exported`]; the table of a module is left in
    /// `tables`.
    fn mark_member(&mut self, binder: Binder, tables: &mut Vec<TableId>) {
        let at = binder.0 as usize;
        match self.binders.kind[at] {
            BinderKind::Type => return self.mark_type(binder),
            BinderKind::Module | BinderKind::ModuleType if self.binders.payload[at] != NONE => {
                tables.push(TableId(self.binders.payload[at]));
            }
            _ => {}
        }
        match self.binders.kind[at].is_constructor() {
            true => self.mark(binder, POSITIVE),
            // With what the bodies of its `let rec` use.
            false => self.mark_used(binder),
        }
    }

    /// The binders of the values that are members of `table` and of the modules in it,
    /// however deep; of an external and through an alias none. 1 step a member.
    pub fn values_in(&self, table: TableId, tables: &mut Vec<TableId>, values: &mut Vec<u32>) {
        tables.clear();
        tables.push(table);
        while let Some(TableId(table)) = tables.pop() {
            let row = self.tables[table as usize];
            for at in row.first..row.first + row.len {
                #[cfg(test)]
                super::steps::tick();
                let binder = self.members[at as usize].target as usize;
                match self.binders.kind[binder] {
                    BinderKind::Let => values.push(binder as u32),
                    BinderKind::Module => tables.push(TableId(self.binders.payload[binder])),
                    _ => {}
                }
            }
        }
    }

    /// 2 steps: a module pushed, armed for warning 60 and bound.
    fn enter_module(&mut self, item: ModuleItem, kind: BinderKind, payload: u32) -> Binder {
        let key = Key::new(item.name, Namespace::Module);
        let binder = self.binders.push(key, payload, item.loc, kind);
        if item.deprecated {
            self.binders.used[binder.0 as usize] |= DEPRECATED;
        }
        if item.hidden {
            self.binders.used[binder.0 as usize] |= HIDDEN;
            self.hidden_modules.push(binder);
        }
        if item.arm {
            self.arm_module(binder);
        }
        self.bind(binder);
        binder
    }

    /// A module is armed for warning 60, unless its name says that it may be unused.
    /// O(1).
    pub fn arm_module(&mut self, binder: Binder) {
        let name = Key(self.binders.key[binder.0 as usize]).name();
        if !matches!(
            self.names.text(name).as_bytes().first(),
            None | Some(b'_' | b'#')
        ) {
            self.arm(binder);
        }
    }
}

impl JsNames {
    /// `check_js_names` (compiler/ml/typemod.ml:649-679) of what was bound in
    /// the current scope since `from`: the first value, extension or module,
    /// in the order declared, whose name in JavaScript an earlier one has. A
    /// value that a later one of its name replaced is no member, and an
    /// `external` has no field. In the unit itself (`toplevel`) `default` keeps
    /// its name.
    ///
    /// Cost: 1 step a binding, O(the names' bytes). A name JavaScript cannot
    /// have, and only that, is spelled anew, which allocates.
    pub fn clash(&mut self, scopes: &mut Scopes, from: u32, toplevel: bool) -> Option<Binder> {
        self.structure = self.structure.checked_add(1).unwrap_or_else(|| {
            self.seen.clear();
            1
        });
        for at in from as usize..scopes.log.len() {
            #[cfg(test)]
            super::steps::tick();
            let binder = scopes.log[at] as usize;
            let key = scopes.binders.key[binder];
            let kind = scopes.binders.kind[binder];
            let field = match kind.js_field() {
                // Two exceptions of one name are two fields; a second module of a name
                // is refused before.
                _ if kind == BinderKind::Extension => true,
                JsField::Value | JsField::Other => scopes.heads[key as usize] == binder as u32,
                JsField::No => false,
            };
            if !field || scopes.binders.used[binder] & HIDDEN != 0 {
                continue;
            }
            let name = js_name(scopes, Key(key).name(), toplevel);
            if name.0 as usize >= self.seen.len() {
                self.seen.resize(scopes.names.len() as usize, 0);
            }
            let last = &mut self.seen[name.0 as usize];
            if *last == self.structure {
                return Some(Binder(binder as u32));
            }
            *last = self.structure;
        }
        None
    }
}

/// The name of a member in JavaScript (`Ext_ident.convert`). O(its bytes).
fn js_name(scopes: &mut Scopes, name: Name, toplevel: bool) -> Name {
    let text = scopes.names.text(name);
    if toplevel && text == "default" {
        return name;
    }
    match convert_ident_cow(text) {
        std::borrow::Cow::Borrowed(same) if same.len() == text.len() => name,
        other => {
            let other = other.into_owned();
            scopes.names.intern(&other)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::scope::{ResolvedKind, WarningKind};
    use super::super::segment::Segment;
    use super::super::steps;
    use super::*;
    use std::sync::Arc;

    struct NoUnits;
    impl UnitSource for NoUnits {
        fn segment(&mut self, _: &str) -> Option<Arc<Segment>> {
            None
        }
    }

    fn unit() -> (Scopes, Structure) {
        let mut s = Scopes::new();
        s.enter();
        let structure = s.enter_structure();
        (s, structure)
    }

    fn key(s: &mut Scopes, text: &str, namespace: Namespace) -> Key {
        Key::new(s.names.intern(text), namespace)
    }

    fn value(s: &mut Scopes, text: &str) -> Binder {
        let key = key(s, text, Namespace::Value);
        let binder = s.binders.push(key, 0, 0, BinderKind::Let);
        s.bind(binder);
        binder
    }

    fn item(s: &mut Scopes, text: &str, loc: u32, deprecated: bool) -> ModuleItem {
        ModuleItem {
            name: s.names.intern(text),
            loc,
            deprecated,
            arm: true,
            hidden: false,
        }
    }

    fn path(s: &mut Scopes, text: &str) -> Vec<Name> {
        text.split('.').map(|name| s.names.intern(name)).collect()
    }

    /// `module text = {values}`.
    fn module(s: &mut Scopes, text: &str, values: &[&str]) -> Binder {
        let structure = s.enter_structure();
        for name in values {
            value(s, name);
        }
        let table = s.leave_structure(structure);
        let item = item(s, text, 0, false);
        s.bind_module(item, table)
    }

    fn alias(s: &mut Scopes, text: &str, target: &str) -> Result<Binder, PathError> {
        let (item, path) = (item(s, text, 0, false), path(s, target));
        s.bind_alias(item, &path, 0, &mut Vec::new(), &mut NoUnits)
    }

    fn open(s: &mut Scopes, text: &str, loc: u32, report: bool) {
        let path = path(s, text);
        let mut modules = Vec::new();
        s.use_module(&path, loc, &mut modules, &mut NoUnits)
            .unwrap();
        let shape = s.open_module(&modules, loc, NONE, report, &mut NoUnits);
        assert!(matches!(shape, Ok(ModuleShape::Structure(_))));
    }

    fn find(s: &mut Scopes, text: &str) -> Option<Binder> {
        let path = path(s, text);
        let found = s.lookup_path(Namespace::Value, &path, &mut Vec::new(), &mut NoUnits);
        found.ok().map(|found| match found.item.kind() {
            ResolvedKind::Binder(binder) => binder,
            other => panic!("{other:?}"),
        })
    }

    /// What [`NameTable::is_plain`] promises: JavaScript has such a name as it is or
    /// with `$$` before it, and it has no `$` itself.
    ///
    /// [`NameTable::is_plain`]: crate::tc::name_table::NameTable::is_plain
    #[test]
    fn plain_names_stay_apart() {
        let mut names = crate::tc::name_table::NameTable::default();
        let mut reserved = 0;
        let mut check = |text: &str| {
            let name = names.intern(text);
            let converted = convert_ident_cow(text);
            if names.is_plain(name) {
                assert!(!text.contains('$'), "{text}");
                let marked = converted == format!("$${text}");
                assert!(marked || converted == text, "{text}: {converted}");
                reserved += u32::from(marked);
            }
        };
        // Every ASCII character, alone and at both ends of a name.
        for char in (0..128u8).map(char::from) {
            for text in [format!("{char}"), format!("{char}a"), format!("a{char}")] {
                check(&text);
            }
        }
        for text in ["delete", "default", "Array", "x1", "\u{e9}t\u{e9}", ""] {
            check(text);
        }
        assert_eq!(reserved, 3, "delete, default and Array");
    }

    #[test]
    fn a_name_is_declared_once_a_structure() {
        let (mut s, unit) = unit();
        module(&mut s, "M", &["x"]);
        let m = key(&mut s, "M", Namespace::Module);
        assert!(s.declared_in(unit, m).is_some());
        // `module N = {module M = {}}` may, before and after its own `M`.
        let inner = s.enter_structure();
        assert_eq!(s.declared_in(inner, m), None);
        module(&mut s, "M", &[]);
        assert!(s.declared_in(inner, m).is_some());
        s.leave_structure(inner);
        assert!(s.declared_in(unit, m).is_some(), "the outer one again");
        // What an open brings is not declared, and a type is no module.
        module(&mut s, "A", &["y"]);
        open(&mut s, "A", 0, true);
        let y = key(&mut s, "y", Namespace::Value);
        assert_eq!(s.declared_in(unit, y), None);
        let m = key(&mut s, "M", Namespace::Type);
        assert_eq!(s.declared_in(unit, m), None);
    }

    /// `module B = {open A; let z = 1}`: `B.y` is not there, `A.y` is.
    #[test]
    fn an_open_brings_no_member() {
        let (mut s, _) = unit();
        module(&mut s, "A", &["y"]);
        let b = s.enter_structure();
        open(&mut s, "A", 0, true);
        assert!(find(&mut s, "y").is_some());
        value(&mut s, "z");
        let table = s.leave_structure(b);
        let b = item(&mut s, "B", 0, false);
        s.bind_module(b, table);
        assert_eq!(find(&mut s, "y"), None);
        assert_eq!(find(&mut s, "B.y"), None);
        assert!(find(&mut s, "B.z").is_some() && find(&mut s, "A.y").is_some());
    }

    /// Reached through an alias of an alias, a member is the binder itself;
    /// an alias keeps the module it was made of when the name is bound again.
    #[test]
    fn an_alias_names_the_same_members() {
        let (mut s, _) = unit();
        let outer = s.enter_structure();
        let m = module(&mut s, "M", &["x"]);
        let table = s.leave_structure(outer);
        let o = item(&mut s, "O", 0, false);
        s.bind_module(o, table);
        alias(&mut s, "N", "O.M").unwrap();
        alias(&mut s, "P", "N").unwrap();
        let x = find(&mut s, "O.M.x").unwrap();
        assert_eq!(find(&mut s, "P.x"), Some(x));
        s.enter();
        module(&mut s, "N", &["other"]);
        assert_eq!((find(&mut s, "N.x"), find(&mut s, "P.x")), (None, Some(x)));
        s.leave();
        assert_ne!(s.binders.used[m.0 as usize] & super::super::scope::USED, 0);
        assert!(alias(&mut s, "Q", "O.Nope").is_err());
        assert!(alias(&mut s, "Q", "Nope").is_err());
        assert_eq!(find(&mut s, "Q.x"), None);
    }

    /// `module O = {@deprecated("m") module M = {}}`, then uses of `O.M`.
    #[test]
    fn a_deprecated_module_is_reported_where_it_is_named() {
        let (mut s, _) = unit();
        let outer = s.enter_structure();
        let inner = s.enter_structure();
        value(&mut s, "x");
        let table = s.leave_structure(inner);
        let m = item(&mut s, "M", 0, true);
        s.bind_module(m, table);
        let table = s.leave_structure(outer);
        let o = item(&mut s, "O", 0, false);
        s.bind_module(o, table);
        let at = |s: &mut Scopes, text: &str, loc| {
            let path = path(s, text);
            let mut modules = Vec::new();
            let found = s.use_module(&path, loc, &mut modules, &mut NoUnits);
            (found.is_ok(), modules.len())
        };
        assert_eq!(at(&mut s, "O", 1), (true, 1));
        assert_eq!(at(&mut s, "O.M", 2), (true, 2));
        assert_eq!(
            at(&mut s, "O.M.K", 3),
            (false, 2),
            "reported, then the error"
        );
        assert_eq!(at(&mut s, "O.K", 4), (false, 1));
        alias(&mut s, "N", "O.M").unwrap();
        assert_eq!(at(&mut s, "N", 5), (true, 1));
        let warned: Vec<_> = s.warnings.iter().map(|w| (w.kind, w.loc)).collect();
        let deprecated = |loc| (WarningKind::Deprecated, loc);
        assert_eq!(warned, [deprecated(2), deprecated(3), deprecated(0)]);
    }

    /// Of two opens of one module the inner is used and the outer is not; an
    /// open that may not report says nothing, now or at the end.
    #[test]
    fn what_opens_report() {
        let (mut s, _) = unit();
        value(&mut s, "x");
        let unused = module(&mut s, "M", &["x"]);
        open(&mut s, "M", 1, true);
        open(&mut s, "M", 2, true);
        let use_x = |s: &mut Scopes| {
            let x = key(s, "x", Namespace::Value);
            let found = s.find(x).unwrap();
            s.use_found(found, x, 9);
        };
        use_x(&mut s);
        use_x(&mut s);
        open(&mut s, "M", 3, false);
        use_x(&mut s);
        open(&mut s, "M", 4, false);
        s.finish();
        let warned: Vec<_> = s.warnings.iter().map(|w| (w.kind, w.loc)).collect();
        assert_eq!(warned.len(), 2, "{warned:?}");
        assert_eq!(warned[0].1, 2, "`x` is shadowed, once");
        assert_eq!(warned[1], (WarningKind::UnusedOpen, 1));
        assert_ne!(s.binders.used[unused.0 as usize] & 1, 0);
    }

    /// `module A = {module I = {module K = {}}}`, a `K` of the unit, `open A`:
    /// `I` and `I.K` use the open, for `I`; the `K` read from `I` is not
    /// one the open brings, so it shadows nothing.
    #[test]
    fn a_module_found_through_an_open_uses_it() {
        for target in ["I", "I.K"] {
            let (mut s, _) = unit();
            module(&mut s, "K", &[]);
            let outer = s.enter_structure();
            let inner = s.enter_structure();
            module(&mut s, "K", &[]);
            let table = s.leave_structure(inner);
            let i = item(&mut s, "I", 0, false);
            s.bind_module(i, table);
            let table = s.leave_structure(outer);
            let a = item(&mut s, "A", 0, false);
            s.bind_module(a, table);
            open(&mut s, "A", 1, true);
            alias(&mut s, "N", target).unwrap();
            assert_eq!(
                s.opens[0].flags & super::super::scope::OPEN_USED,
                1,
                "{target}"
            );
            assert!(s.warnings.is_empty(), "{target}: {:?}", s.warnings);
        }
    }

    #[test]
    fn one_javascript_name_a_structure() {
        let mut js = JsNames::default();
        let mut clash = |make: &dyn Fn(&mut Scopes), toplevel| {
            let (mut s, unit) = unit();
            make(&mut s);
            js.clash(&mut s, unit.log, toplevel)
                .map(|binder| Key(s.binders.key[binder.0 as usize]).name())
                .map(|name| s.names.text(name).to_string())
        };
        let two = |a: &'static str, b: &'static str| {
            move |s: &mut Scopes| {
                value(s, a);
                value(s, b);
            }
        };
        assert_eq!(clash(&two("delete", "$$delete"), true).unwrap(), "$$delete");
        assert_eq!(clash(&two("$$delete", "delete"), true).unwrap(), "delete");
        assert_eq!(clash(&two("x", "x"), true), None, "one replaces the other");
        assert_eq!(clash(&two("default", "$$default"), true), None);
        assert!(clash(&two("default", "$$default"), false).is_some());
        let module_then_value = |s: &mut Scopes| {
            module(s, "P", &["q"]);
            value(s, "P");
        };
        assert_eq!(clash(&module_then_value, false).unwrap(), "P");
        // Two structures have a name each.
        let nested = |s: &mut Scopes| {
            module(s, "P", &["q"]);
            value(s, "q");
        };
        assert_eq!(clash(&nested, true), None);
    }

    /// `f01.res` of the slice's OCaml programs, by the names that warn.
    #[test]
    fn what_a_unit_exports_is_used() {
        fn armed(s: &mut Scopes, text: &str, kind: BinderKind) -> Binder {
            let key = key(s, text, kind.namespace());
            let binder = s.binders.push(key, NONE, 0, kind);
            s.bind(binder);
            s.arm(binder);
            binder
        }
        fn members(s: &mut Scopes, tag: &str) {
            armed(s, &format!("v{tag}1"), BinderKind::Let);
            for (text, kind) in [
                ("t", BinderKind::Type),
                ("C", BinderKind::Constructor),
                ("C", BinderKind::Constructor),
                ("E", BinderKind::Extension),
                ("e", BinderKind::External),
            ] {
                armed(s, &format!("{text}{tag}"), kind);
            }
        }
        let (mut s, unit) = unit();
        members(&mut s, "0");
        armed(&mut s, "twice", BinderKind::Let);
        armed(&mut s, "twice", BinderKind::Let);
        // `module M = {module N = {..}; let twice; let twice}`
        let m = s.enter_structure();
        let n = s.enter_structure();
        members(&mut s, "N");
        let table = s.leave_structure(n);
        let i = item(&mut s, "N", 0, false);
        s.bind_module(i, table);
        armed(&mut s, "again", BinderKind::Let);
        armed(&mut s, "again", BinderKind::Let);
        let table = s.leave_structure(m);
        let i = item(&mut s, "M", 0, false);
        s.bind_module(i, table);
        // `let f = () => {module L = {..}}`, and an alias of it nobody can name.
        s.enter();
        let l = s.enter_structure();
        members(&mut s, "L");
        let table = s.leave_structure(l);
        let i = item(&mut s, "L", 0, false);
        s.bind_module(i, table);
        s.leave();
        s.mark_exported(unit.log);
        s.finish();
        let mut warned: Vec<_> = (s.warnings.iter())
            .map(|w| Key(s.binders.key[w.a as usize]).name())
            .map(|name| s.names.text(name).to_string())
            .collect();
        warned.sort();
        let expected = ["CL", "CL", "EL", "L", "again", "eL", "tL", "twice", "vL1"];
        assert_eq!(warned, expected);
    }

    /// `let v; %%private(let v; let i)`: the second `v` is what a use finds and
    /// the first is what the structure has.
    #[test]
    fn what_is_private_is_no_member() {
        let (mut s, unit) = unit();
        let m = s.enter_structure();
        let public = value(&mut s, "v");
        s.arm(public);
        // The user's own value of the name the front end makes up.
        value(&mut s, "local_1");
        let hidden = s.enter_structure();
        let private = value(&mut s, "v");
        s.arm(private);
        let inner = value(&mut s, "i");
        s.arm(inner);
        let secret = s.leave_structure(hidden);
        let made = item(&mut s, "local_1", 0, false);
        let made = ModuleItem {
            arm: false,
            hidden: true,
            ..made
        };
        s.bind_module(made, secret);
        s.open(secret, 0, NONE, OPEN_OVERRIDE);
        let v = key(&mut s, "v", Namespace::Value);
        let found = s.find(v).expect("in scope");
        assert_eq!(found.item.kind(), ResolvedKind::Binder(private));
        assert_eq!(JsNames::default().clash(&mut s, m.log, false), None);
        let table = s.leave_structure(m);
        assert_eq!(s.tables[table.0 as usize].len, 2);
        let member = s.search(table, v).expect("the public one");
        assert_eq!(s.members[member as usize].target, public.0);
        // The same at the top of the unit.
        s.bind_module(made, secret);
        let made = item(&mut s, "M", 0, false);
        s.bind_module(made, table);
        s.mark_exported(unit.log);
        s.finish();
        let warned: Vec<_> = s.warnings.iter().map(|w| w.a).collect();
        assert_eq!(warned, [private.0, inner.0]);
    }

    /// `f08.res` of the slice's OCaml programs: `K.K2.v` for a name that two
    /// opens lead to, `Al.v` through an alias, whichever way it is found.
    #[test]
    fn a_warning_has_the_path_of_the_opens() {
        let (mut s, _) = unit();
        let k = s.enter_structure();
        let k2 = s.enter_structure();
        let v = value(&mut s, "v");
        s.deprecate(v, "deep", false);
        let table = s.leave_structure(k2);
        let made = item(&mut s, "K2", 0, false);
        s.bind_module(made, table);
        let table = s.leave_structure(k);
        let made = item(&mut s, "K", 0, false);
        s.bind_module(made, table);
        let mut said = Vec::new();
        let mut says = |s: &mut Scopes, text: &str| {
            let names = path(s, text);
            let mut modules = Vec::new();
            let found = s
                .lookup_path(Namespace::Value, &names, &mut modules, &mut NoUnits)
                .unwrap();
            let key = key(s, "v", Namespace::Value);
            s.use_path(&modules, found, key, 0);
            let mut at = s.warnings.last().expect("deprecated").b;
            let mut names = Vec::new();
            while at != NONE {
                let row = s.paths[at as usize];
                names.insert(0, s.names.text(row.name).to_string());
                at = row.parent;
            }
            said.push(names.join("."));
        };
        says(&mut s, "K.K2.v");
        open(&mut s, "K", 1, false);
        open(&mut s, "K2", 2, false);
        says(&mut s, "v");
        says(&mut s, "K2.v");
        alias(&mut s, "Al", "K2").unwrap();
        says(&mut s, "Al.v");
        open(&mut s, "Al", 3, false);
        says(&mut s, "v");
        assert_eq!(said, ["K.K2.v", "K.K2.v", "K.K2.v", "Al.v", "Al.v"]);
    }

    /// Modules one in another, each with a name of the one around it.
    #[test]
    fn nested_structures_are_linear() {
        for n in [1_000u64, 10_000] {
            let (mut s, _) = unit();
            let mut js = JsNames::default();
            let count = steps::scope(|| {
                let mut open = Vec::new();
                for _ in 0..n {
                    open.push(s.enter_structure());
                    value(&mut s, "x");
                }
                while let Some(structure) = open.pop() {
                    assert_eq!(js.clash(&mut s, structure.log, false), None);
                    let table = s.leave_structure(structure);
                    let m = item(&mut s, "M", 0, false);
                    s.bind_module(m, table);
                }
            });
            assert!(count <= 12 * n, "{count}");
            let count = steps::scope(|| s.mark_exported(0));
            assert!(count <= 2 * n + 2, "{count}");
        }
    }
}
