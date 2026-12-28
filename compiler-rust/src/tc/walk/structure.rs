//! Structures: the items of a unit and of the modules in it, `let module` and a
//! local `open` (R5b-5, CHECKER_REWRITE.md 10.22, decisions 110 to 122).
//!
//! The items of a structure are a frame of the one loop, since `module M = {let x =
//! {module N = {..}}}` nests items in expressions in items. The unit's are the frame
//! at the bottom. What needs no expression is done in [`Walker::next_item`]'s loop.

use super::super::decl::VARIANT;
use super::super::expand::Scope;
use super::super::graph::{CONSTR, NONE, Ty, VAR};
use super::super::include::Tables;
use super::super::module::{ModuleItem, Structure};
use super::super::names::{ModuleShape, PathError, PathErrorKind};
use super::super::report::read_module_deprecation;
use super::super::scope::{Binder, Key, Namespace, POSITIVE, WarningKind};
use super::super::unit::{
    Built, Group, Item, Items, ModuleForm, built_module, is_signature, scan_group,
};
use super::super::{Declined, Stop, foreign};
use super::expr::UNIT;
use super::typetexp::AnnotState;
use super::attributes::Messages;
use super::{
    BoundLens, ErrorKind, FixedRow, Flow, FrameKind, NONEXPANSIVE, START, Typed, Walk, Walker,
};
use crate::parse_arena::{ExprIdx, LidentIdx, LocIdx, ModExprIdx};
use crate::parser::Longident;
use crate::parser::ast::{
    Attributes, ExpressionDesc, ExtensionConstructor, ExtensionConstructorKind, Loc,
    OpenDescription, OverrideFlag, StringLoc, TypeDeclaration, TypeKind,
};
use crate::types::typemod::written_attributes;

/// What the frame of a structure asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Waiting {
    /// An expression that is an item.
    Expression,
    /// The structure of a `module X = {..}`, the signature of a `module X: {..}`.
    Module,
}

/// A structure whose items are being checked: 64 bytes, a row of
/// [`super::WalkState::structures`], the innermost last.
#[derive(Clone, Copy, Debug)]
pub struct OpenStructure {
    /// The module expression or module type (`Items::inside`); [`NONE`]: the unit.
    pub node: u32,
    /// The item to do next.
    next: u32,
    pub names: Structure,
    /// The level outside of it.
    floor: u32,
    /// That of the types it declares, but for a group with a level of its own; the first
    /// of those made in it. [`Scope::NONE`] for the unit, which nothing is outside of.
    scope: Scope,
    /// Its number (`aliased::OwnTypes`).
    number: u32,
    /// [`NONEXPANSIVE`] while every value and module of it is
    /// (`is_nonexpansive_mod`, compiler/ml/typecore.ml:2132).
    flags: u32,
    waiting: Waiting,
    /// The module of a `let module`.
    local: bool,
    /// Outside of it may be variables that no type declared in it can become:
    /// each has a level from the start.
    scoped: bool,
    /// [`super::WalkState::weak`] outside of it.
    weak: bool,
    /// It is no part of what the unit publishes: in a `let module`.
    hidden: bool,
    /// Where the rows of its items begin.
    bound: BoundLens,
}

impl<'a> Walker<'a> {
    /// The items of the unit, the scope of which stays open. On `Err` the unit is
    /// dropped: `unit::Worker::reset` forgets what stands.
    ///
    /// Cost: what each item says, 1 step an item, and of a module
    /// [`Walker::end_structure`].
    pub fn unit(&mut self) -> Result<Structure, Stop> {
        debug_assert!(self.w.structures.is_empty());
        self.enter_structure(NONE, START, false);
        let walked = self.next_item().and_then(|flow| self.run(0, flow));
        if let Err(stop) = walked {
            self.give_back(0);
            return Err(stop);
        }
        let unit = self.w.structures.pop().expect("the unit's");
        Ok(unit.names)
    }

    /// O(1): whether the item being checked is one of the unit itself.
    pub(in crate::tc) fn in_unit(&self) -> bool {
        self.w.structures.len() == 1
    }

    /// The item that is being checked is one of the structure around the one that ended.
    /// O(1).
    fn outer_item(&mut self) {
        // A test can check an expression by itself.
        let Some(open) = self.w.structures.last() else {
            return;
        };
        let items = self.unit.inside(self.annot.arena, open.node);
        self.item = items.item(self.annot.arena, open.next as usize - 1);
    }

    /// `binder` is a value of the innermost structure, in the order of its exports. O(1).
    pub(in crate::tc) fn export(&mut self, binder: Binder) {
        let scopes = &self.annot.scopes;
        let name = Key(scopes.binders.key[binder.0 as usize]).name();
        self.w.odd_names |= self.in_unit() && !scopes.names.is_plain(name);
        self.w.exports.push(binder);
    }

    /// The bindings of the item are done, with `flags`: the next item, at once and not
    /// through [`Walker::resume_structure`], since the structure's frame is the one below.
    pub(super) fn end_bindings(&mut self, flags: u32) -> Result<Flow, Stop> {
        let open = self.w.structures.last_mut().expect("an item is checked");
        open.flags &= flags;
        self.next_item()
    }

    /// `type_structure` (compiler/ml/typemod.ml:1425). A module's items are one
    /// level up: what it leaves with a variable in it is lowered below the types it
    /// declares ([`Walker::close_weak`]), and a node of it says that it may name one.
    /// Its items are [`Walker::next_item`]'s. O(1).
    fn enter_structure(&mut self, node: u32, walk: Walk, local: bool) {
        let floor = self.annot.c.g.level;
        let weak = std::mem::replace(&mut self.w.weak, false);
        let outer = self.w.structures.last().is_some_and(|open| open.scoped);
        if node != NONE {
            self.annot.c.g.begin_def();
        }
        // `warning_scope []` (1717): a floating attribute holds to the end of it.
        self.annot.scopes.warning_sets.enter();
        let names = self.annot.scopes.enter_structure();
        let around = self.w.structures.last().map_or(NONE, |open| open.number);
        let number = self.annot.st.foreign.own.enter(around);
        self.push_frame(ExprIdx(NONE), FrameKind::Structure, walk);
        self.w.structures.push(OpenStructure {
            node,
            next: 0,
            names,
            floor,
            scope: match node {
                NONE => Scope::NONE,
                _ => self.annot.c.types.add_scope(0),
            },
            number,
            flags: NONEXPANSIVE,
            waiting: Waiting::Expression,
            local,
            scoped: local || weak || outer,
            weak,
            hidden: local || self.w.structures.last().is_some_and(|open| open.hidden),
            bound: self.w.bound_lens(),
        });
    }

    /// What the frame of the innermost structure asked for is done.
    pub(super) fn resume_structure(&mut self, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.structures.last_mut().expect("its frame is open");
        match open.waiting {
            Waiting::Expression => {
                let Item::Evaluated(node, attributes) = self.item else {
                    unreachable!("an expression was asked for");
                };
                self.end_expression_item(node, child)?;
                self.annot.close_warnings(attributes);
            }
            Waiting::Module => {
                let form = self.item.module(self.annot.arena);
                let form = form.expect("a module was asked for");
                self.annot.close_warnings(form.inner);
                self.annot.close_warnings(form.attributes);
                let binder = match form.is_type {
                    true => self.bind_module_type(form, false, self.w.table.0)?,
                    false => {
                        let open = self.w.structures.last_mut().expect("its frame is open");
                        open.flags &= child.flags;
                        self.bind_structure(form.name, form.loc, form.attributes)?
                    }
                };
                self.w.modules.push(binder);
            }
        }
        self.next_item()
    }

    /// The items of the innermost structure from the next one on, those of a module
    /// that starts with them, up to one that asks for a child, or the end. A loop: a
    /// module in n others uses no stack.
    fn next_item(&mut self) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        loop {
            #[cfg(test)]
            super::super::steps::tick();
            // Of the module after `Pervasives`, an open, a group.
            self.set_environment();
            let open = self.w.structures.last_mut().expect("its frame is open");
            let items = self.unit.inside(arena, open.node);
            let at = open.next as usize;
            if at == items.len() {
                return self.end_structure();
            }
            open.next += 1;
            self.item = items.item(arena, at);
            match self.item {
                Item::Types(recursive, group) => self.type_item(at as u32, recursive, group)?,
                Item::Values(recursive, bindings) => {
                    return self.enter_bindings(recursive, bindings);
                }
                Item::Evaluated(node, attributes) => {
                    open.waiting = Waiting::Expression;
                    return self.enter_expression_item(node, attributes);
                }
                Item::Declared(value, loc) => {
                    let written = written_attributes(value);
                    self.annot.open_warnings(&written, Messages::Say)?;
                    self.declared_value(value, loc)?;
                    self.annot.close_warnings(&value.pval_attributes);
                }
                Item::Derived(idx) => self.derived_item(idx)?,
                item @ (Item::Module(_) | Item::ModuleOf(_) | Item::ModuleType(_)) => {
                    open.waiting = Waiting::Module;
                    self.module_item(item.module(arena).expect("a module"))?;
                }
                Item::Open(open) => self.open_item(open)?,
                Item::Exception(declared) => self.exception_of_structure(declared)?,
                Item::Warnings(attribute) => {
                    self.annot.warning_attribute(attribute, Messages::Say)?;
                }
                Item::Nothing => {}
                Item::Declined(reason) => return Err(Stop::Declined(reason)),
            }
        }
    }

    /// The end of a structure (decision 111): the names of its members in
    /// JavaScript (compiler/ml/typemod.ml:1310), its scope sealed and left, and what
    /// it leaves weak. The table is left in `WalkState::table`; the answer has no type.
    /// Of the unit nothing: its scope stays open.
    ///
    /// Cost: `JsNames::clash` and `Scopes::leave_structure`; with a weak variable
    /// [`Walker::close_weak`].
    fn end_structure(&mut self) -> Result<Flow, Stop> {
        let open = *self.w.structures.last().expect("its frame is open");
        let typed = Typed {
            ty: Ty(NONE),
            flags: open.flags,
        };
        self.pop_frame();
        self.annot.scopes.warning_sets.leave();
        if open.node == NONE {
            return Ok(Flow::Done(typed));
        }
        let clash = self
            .w
            .js_names
            .clash(self.annot.scopes, open.names.log, false);
        if let Some(binder) = clash {
            let loc = self.annot.scopes.binders.loc[binder.0 as usize];
            return Err(self.refuse(ErrorKind::JsNameClash, loc, binder.0));
        }
        let end = self.annot.scopes.binders.len();
        // Those of the modules in it are met again, as OCaml includes them again.
        let rows = self.w.fixed_rows.iter_mut().rev();
        for row in rows.take_while(|row| row.binder >= open.names.first) {
            #[cfg(test)]
            super::super::steps::tick();
            row.end = row.end.min(end);
        }
        self.w.table = self.annot.scopes.leave_structure(open.names);
        let own = &mut self.annot.st.foreign.own;
        own.leave(open.number, self.w.table.0);
        self.w
            .end_bound(open.node, open.names.first, open.bound, !open.hidden);
        self.w.structures.pop();
        self.outer_item();
        if self.w.weak {
            self.close_weak(&open);
        } else if !open.scoped {
            self.annot.c.g.level = open.floor;
        }
        // What a `let module` leaves is no part of a value of the unit.
        self.w.weak = open.weak || self.w.weak && !open.local;
        Ok(Flow::Done(typed))
    }

    /// A module leaves a variable that is not generic: `Mtype.lower_nongen`
    /// (compiler/ml/typemod.ml:1561). For a `let module` it is not called, and the
    /// identifier is made after the module (compiler/ml/typecore.ml:3737), so a path
    /// through it is as late: the same rule. A type declared before the module may fill it
    /// later, none of the module and none after it. So the scopes of the module get a
    /// level, the variables the one outside, and what follows stays a level up.
    ///
    /// Cost: 1 step a scope made in the module and a member of it, and
    /// `Checker::lower_variables` of its values. A module in n others that all leave
    /// the variable pays it n times, as OCaml does.
    #[cold]
    fn close_weak(&mut self, open: &OpenStructure) {
        self.annot.c.types.close_scopes(open.scope, open.floor + 1);
        let leaving = &mut self.w.leaving;
        leaving.values.clear();
        let (tables, values) = (&mut leaving.tables, &mut leaving.values);
        self.annot.scopes.values_in(self.w.table, tables, values);
        let (schemes, payloads) = (&self.w.schemes, &self.annot.scopes.binders.payload);
        let types = values.iter();
        let types = types.map(|&value| schemes[payloads[value as usize] as usize].ty);
        self.annot.c.lower_variables(types, open.floor);
    }

    /// `Pstr_type` (compiler/ml/typemod.ml:1521): a name once a structure, then
    /// `Decls::check_group`. Cost: that, and 1 step a declaration; a group of two or
    /// more marks its names.
    fn type_item(
        &mut self,
        item: u32,
        recursive: bool,
        group: &'a [TypeDeclaration],
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let open = *self.w.structures.last().expect("an item is checked");
        if open.node != NONE {
            // Those of the unit were asked for before the first item.
            scan_group(arena, group).map_err(Stop::Declined)?;
        }
        if group.len() > 1 {
            self.begin_patterns();
        }
        for declaration in group {
            let name = self.name(declaration.ptype_name.txt);
            let key = Key::new(name, Namespace::Type);
            let mut again = self.annot.scopes.declared_in(open.names, key).is_some();
            if group.len() > 1 {
                let at = name.0 as usize;
                if at >= self.w.named.len() {
                    let names = self.annot.scopes.names.len() as usize;
                    self.w.named.resize(names, 0);
                }
                let last = std::mem::replace(&mut self.w.named[at], self.w.pattern_group);
                again |= last == self.w.pattern_group;
            }
            if again {
                let loc = declaration.ptype_name.loc.0;
                return Err(self.refuse(ErrorKind::RepeatedName, loc, key.0));
            }
        }
        // The declarations are later than every type of a value so far, so a variable
        // left in one cannot become them (`init_def (Ident.current_time ())`,
        // compiler/ml/typemod.ml:1696; `get_level`, compiler/ml/ctype.ml:562).
        // Without such a variable nothing could, and theirs is the structure's.
        if self.w.weak {
            self.annot.c.g.begin_def();
        }
        self.decls.check_group(&mut self.annot, recursive, group)?;
        let first = self.decls.group;
        if open.node != NONE {
            // Its variant is named outside the module and not inside
            // (`Datarepr.set_row_name`, compiler/ml/env.ml:1670); here the type has one
            // row for both.
            for type_index in first..first + self.decls.group_len {
                let row = self.decls.rows[type_index as usize];
                let params = row.params as usize..row.params as usize + usize::from(row.arity);
                let params = &self.decls.params[params];
                if foreign::needs_a_name(self.annot.c, type_index, params, row.manifest) {
                    return Err(Stop::Declined(Declined::NamedVariant));
                }
            }
        }
        if is_signature(open.node) {
            self.build_constructors(first);
        }
        // `check_abbrev` of each (compiler/ml/typedecl.ml:1674), the last step of a group.
        for (type_index, declaration) in (first..).zip(group) {
            if declaration.ptype_manifest.is_some()
                && declaration.ptype_kind != TypeKind::Ptype_abstract
            {
                self.reexport(type_index)?;
            }
        }
        let types = &mut self.annot.c.types;
        let scope = match self.w.weak || open.scoped {
            true => types.add_scope(self.annot.c.g.level),
            false => open.scope,
        };
        if scope != Scope::NONE {
            // The `t#row` of the group too.
            let rows = self.decls.group_rows..first + self.decls.group_len;
            for row in &mut types.rows[rows.start as usize..rows.end as usize] {
                row.scope = scope;
            }
        }
        for type_index in self.decls.group_rows..first {
            let binder = self.decls.uses.binders[type_index as usize][0];
            self.w.fixed_rows.push(FixedRow { binder, end: NONE });
            let owner = self.decls.rows[type_index as usize].members;
            self.annot.st.foreign.own.fixed(type_index, owner);
        }
        let own = &mut self.annot.st.foreign.own;
        own.group(self.decls.group_rows, open.number);
        if open.node != NONE {
            for type_index in first..first + self.decls.group_len {
                let row = self.decls.rows[type_index as usize];
                let params = row.params as usize..row.params as usize + usize::from(row.arity);
                let params = &self.decls.params[params];
                own.body(self.annot.c, type_index, params, row.manifest);
            }
        }
        self.w.groups.push(Group {
            item,
            first,
            structure: open.node,
        });
        Ok(())
    }

    /// Nobody is told that a constructor of a signature is never built
    /// (`is_in_signature`, compiler/ml/env.ml:1826): those of the group from `first` on
    /// count as built. 1 step each.
    fn build_constructors(&mut self, first: u32) {
        for type_index in first..first + self.decls.group_len {
            let row = self.decls.rows[type_index as usize];
            if row.kind == VARIANT {
                let [_, binder] = self.decls.uses.binders[type_index as usize];
                for at in 0..row.member_len {
                    self.annot.scopes.mark(Binder(binder + at), POSITIVE);
                }
            }
        }
    }

    /// `Declarations::reexport` of a type of the unit, and its cost.
    fn reexport(&mut self, type_index: u32) -> Result<(), Stop> {
        let mut repeated = std::mem::take(&mut self.w.repeated);
        let mut tables = Tables {
            c: &mut *self.annot.c,
            scopes: &mut *self.annot.scopes,
            decls: &mut *self.decls,
            st: &mut *self.annot.st,
            w: &*self.w,
            units: &mut *self.annot.units,
            arena: self.annot.arena,
            items: self.unit,
        };
        let same = repeated.reexport(&mut tables, type_index);
        self.w.repeated = repeated;
        if same? {
            let c = &mut *self.annot.c;
            let end = c.types.end_of(&mut c.g, type_index);
            self.decls.uses.repeat(end);
            return Ok(());
        }
        let loc = self.decls.rows[type_index as usize].loc;
        Err(self.refuse(ErrorKind::NotRepeated, loc, type_index))
    }

    /// `Pstr_exception` (compiler/ml/typemod.ml:1541): a name once a structure among its
    /// exceptions, asked before the arguments are read, then
    /// [`Walker::exception_item`]. A structure that declares one is expansive, one that
    /// binds it again is not (compiler/ml/typecore.ml:2153). (R5b-6)
    fn exception_of_structure(&mut self, declared: &ExtensionConstructor) -> Result<(), Stop> {
        let open = *self.w.structures.last().expect("an item is checked");
        let name = self.name(declared.pext_name.txt);
        let key = Key::new(name, Namespace::Extension);
        if self.annot.scopes.declared_in(open.names, key).is_some() {
            let loc = declared.pext_name.loc.0;
            return Err(self.refuse(ErrorKind::RepeatedExtension, loc, name.0));
        }
        let items = self.unit.inside(self.annot.arena, open.node);
        let binder = self.exception_item(declared, matches!(items, Items::Implementation(_)))?;
        self.w.extensions.push(binder);
        if let ExtensionConstructorKind::Pext_decl(..) = declared.pext_kind {
            let open = self.w.structures.last_mut().expect("an item is checked");
            open.flags = 0;
        }
        Ok(())
    }

    /// `Pstr_module`, `Psig_module` and `transl_modtype_decl`
    /// (compiler/ml/typemod.ml:1546, 831, 923): a name once a structure, asked before the
    /// module is read. A structure is entered, a path is done.
    fn module_item(&mut self, form: ModuleForm<'a>) -> Result<(), Stop> {
        let namespace = match form.is_type {
            true => Namespace::ModuleType,
            false => Namespace::Module,
        };
        let key = Key::new(self.name(form.name.txt), namespace);
        let names = self.w.structures.last().expect("an item is checked").names;
        if self.annot.scopes.declared_in(names, key).is_some() {
            let loc = form.name.loc.0;
            return Err(self.refuse(ErrorKind::RepeatedName, loc, key.0));
        }
        self.annot.open_warnings(form.attributes, Messages::Say)?;
        self.annot.open_warnings(form.inner, Messages::Say)?;
        match form.built {
            Built::Abstract => {
                let binder = self.bind_module_type(form, false, NONE)?;
                self.annot.close_warnings(form.attributes);
                self.w.modules.push(binder);
            }
            Built::Path(lid) if form.is_type => {
                let binder = self.name_module_type(form, lid)?;
                self.annot.close_warnings(form.inner);
                self.annot.close_warnings(form.attributes);
                self.w.modules.push(binder);
            }
            Built::Path(lid) => {
                // As the types of `type_item`.
                if self.w.weak {
                    self.annot.c.g.begin_def();
                }
                let open = self.w.structures.last().expect("an item is checked");
                let scope = match self.w.weak || open.scoped {
                    true => self.annot.c.types.add_scope(self.annot.c.g.level),
                    false => open.scope,
                };
                let mut item = self.module_row(form.name, form.loc, form.attributes);
                let arm = std::mem::replace(&mut item.arm, false);
                let binder = self.bind_alias(item, form.attributes, lid, scope)?;
                self.annot.close_warnings(form.inner);
                self.annot.close_warnings(form.attributes);
                self.w.modules.push(binder);
                // Its own warning is outside of them, as that of a structure.
                if arm {
                    self.annot.scopes.arm_module(binder);
                }
            }
            Built::Structure(node) => {
                let walk = self.w.frames.last().expect("the structure's").walk;
                self.enter_structure(node, walk.infer(), false);
            }
        }
        Ok(())
    }

    /// The scope of the attributes of a module expression (1257).
    fn open_module_expression(&mut self, node: ModExprIdx) -> Result<(), Stop> {
        let attributes = &self.annot.arena.get_mod_expr(node).pmod_attributes;
        self.annot.open_warnings(attributes, Messages::Say)
    }

    /// The end of [`Walker::open_module_expression`].
    fn close_module(&mut self, node: ModExprIdx) {
        let attributes = &self.annot.arena.get_mod_expr(node).pmod_attributes;
        self.annot.close_warnings(attributes);
    }

    /// How a module is bound. One comparison an attribute.
    fn module_row(&mut self, name: &StringLoc, loc: u32, attributes: &Attributes) -> ModuleItem {
        let arena = self.annot.arena;
        ModuleItem {
            name: self.name(name.txt),
            loc,
            deprecated: false,
            // `check_usage`, compiler/ml/env.ml:1774. That of a `let module` has no
            // place at all.
            arm: loc != NONE && !arena.loc_ghost(LocIdx(loc)),
            // `rescript_hide_attributes`, compiler/ml/typemod.ml:52.
            hidden: attributes
                .iter()
                .any(|(name, _)| arena.get_string(name.txt) == "internal.local"),
        }
    }

    /// `module X = {..}` whose table is `WalkState::table`.
    fn bind_structure(
        &mut self,
        name: &StringLoc,
        loc: u32,
        attributes: &Attributes,
    ) -> Result<Binder, Stop> {
        let item = self.module_row(name, loc, attributes);
        let binder = self.annot.scopes.bind_module(item, self.w.table);
        self.annot.st.foreign.own.name(binder.0);
        read_module_deprecation(self.annot.arena, self.annot.scopes, binder, attributes)?;
        Ok(binder)
    }

    /// A module type; `items` as `Scopes::bind_module_type` has them. Its structure ended
    /// last when it has one.
    fn bind_module_type(
        &mut self,
        form: ModuleForm<'_>,
        is_name: bool,
        items: u32,
    ) -> Result<Binder, Stop> {
        let name = self.name(form.name.txt);
        let scopes = &mut *self.annot.scopes;
        let binder = scopes.bind_module_type(name, form.loc, is_name, items);
        if !is_name && items != NONE {
            self.annot.st.foreign.own.name(binder.0);
        }
        read_module_deprecation(self.annot.arena, scopes, binder, form.attributes)?;
        Ok(binder)
    }

    /// `module type T = S` (`Typetexp.find_modtype`): `S` and the modules of its path are
    /// used. The cost of `Annot::find_path`.
    fn name_module_type(
        &mut self,
        form: ModuleForm<'_>,
        lid: &Loc<LidentIdx>,
    ) -> Result<Binder, Stop> {
        let loc = lid.loc.0;
        let path = self.annot.arena.get_longident(lid.txt);
        let last = Key::new(self.annot.component(path)?, Namespace::ModuleType);
        let found = match path {
            Longident::Lident(_) => {
                self.annot.st.modules.clear();
                self.annot.find_in_scope(last, loc)
            }
            _ => self.annot.find_path(Namespace::ModuleType, path, loc),
        };
        let found = match found {
            Err(Stop::Error) => {
                let unbound = self.annot.st.unbound.expect("written with the error");
                let kind = match unbound.error.kind {
                    PathErrorKind::Unbound => ErrorKind::UnboundModuleType,
                    _ => ErrorKind::UnboundModule,
                };
                return Err(self.refuse(kind, unbound.loc, unbound.error.word()));
            }
            found => found?,
        };
        let AnnotState {
            modules, foreign, ..
        } = &mut *self.annot.st;
        self.annot.scopes.use_path(modules, found, last, loc);
        let instance = foreign.path_instance(self.annot.scopes, modules, found.layer);
        let binder = self.bind_module_type(form, true, found.item.0)?;
        if instance != NONE {
            self.w.alias_names.push((binder.0, instance));
        }
        Ok(binder)
    }

    /// `module N = M`, `M` as it is written: an alias on the way is not followed. `scope`
    /// is that of the types spelled through it (`ForeignTypes::set_alias`).
    fn bind_alias(
        &mut self,
        item: ModuleItem,
        attributes: &Attributes,
        lid: &Loc<LidentIdx>,
        scope: Scope,
    ) -> Result<Binder, Stop> {
        self.spell_module(lid)?;
        let AnnotState {
            path,
            modules,
            foreign,
            ..
        } = &mut *self.annot.st;
        let units = &mut *self.annot.units;
        let bound = self
            .annot
            .scopes
            .bind_alias(item, path, lid.loc.0, modules, units);
        match bound {
            Ok(binder) => {
                let instance = foreign.path_instance(self.annot.scopes, modules, NONE);
                if instance != NONE {
                    self.w.alias_names.push((binder.0, instance));
                }
                let open = self.w.structures.last().expect("an item is checked");
                foreign.set_alias(binder.0, scope, open.number);
                read_module_deprecation(self.annot.arena, self.annot.scopes, binder, attributes)?;
                Ok(binder)
            }
            Err(error) => Err(self.no_module(error, lid.loc.0)),
        }
    }

    /// The components of the path of a module into `AnnotState::path`. 1 step each.
    fn spell_module(&mut self, lid: &Loc<LidentIdx>) -> Result<(), Stop> {
        let path = self.annot.arena.get_longident(lid.txt);
        self.annot.spell(path)
    }

    /// The error of the path of a module.
    #[cold]
    fn no_module(&mut self, error: PathError, loc: u32) -> Stop {
        match error.kind {
            PathErrorKind::Abstract | PathErrorKind::Application | PathErrorKind::Unsupported => {
                Stop::Declined(foreign::declined(error.kind))
            }
            PathErrorKind::Unbound
            | PathErrorKind::UnboundModule
            | PathErrorKind::Functor
            | PathErrorKind::MissingAlias
            | PathErrorKind::RecursiveModule => {
                self.refuse(ErrorKind::UnboundModule, loc, error.word())
            }
        }
    }

    /// `Pstr_open`.
    fn open_item(&mut self, open: &'a OpenDescription) -> Result<(), Stop> {
        self.annot
            .open_warnings(&open.popen_attributes, Messages::Say)?;
        self.open_module(&open.popen_lid, open.popen_override, open.popen_loc.0)?;
        self.annot.close_warnings(&open.popen_attributes);
        Ok(())
    }

    /// `type_open_` (compiler/ml/typemod.ml:85-111) in the current scope; `loc` is
    /// that of the whole open. The cost of `Scopes::use_module`,
    /// `ForeignTypes::module_instance` and `Scopes::open_module`.
    fn open_module(
        &mut self,
        lid: &Loc<LidentIdx>,
        hides: OverrideFlag,
        loc: u32,
    ) -> Result<(), Stop> {
        self.spell_module(lid)?;
        let report = hides == OverrideFlag::Fresh && !self.annot.arena.loc_ghost(LocIdx(loc));
        let AnnotState {
            path,
            modules,
            foreign,
            ..
        } = &mut *self.annot.st;
        let (scopes, units) = (&mut *self.annot.scopes, &mut *self.annot.units);
        modules.clear();
        let opened = scopes
            .use_module(path, lid.loc.0, modules, units)
            .and_then(|_| {
                let root = foreign.module_instance(scopes, units, modules, NONE);
                scopes.open_module(modules, loc, root, report, units)
            });
        match opened {
            Ok(ModuleShape::Structure(_)) => {
                self.set_environment();
                Ok(())
            }
            Ok(ModuleShape::Abstract(_)) => Err(Stop::Declined(Declined::AbstractModule)),
            Ok(ModuleShape::Functor) => {
                Err(self.refuse(ErrorKind::StructureExpected, lid.loc.0, NONE))
            }
            Err(error) => Err(self.no_module(error, lid.loc.0)),
        }
    }

    /// `Pexp_open` (compiler/ml/typecore.ml:3809): the open in a scope of its own, and
    /// the body as if it stood there, expansive or not.
    pub(super) fn enter_open(
        &mut self,
        node: ExprIdx,
        parts: &'a (OverrideFlag, Loc<LidentIdx>, ExprIdx),
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Open, walk);
        self.annot.scopes.enter();
        self.open_module(&parts.1, parts.0, self.location(node))?;
        Ok(self.child(parts.2, walk))
    }

    /// The body of a local `open` is typed. Its row has the path of the open
    /// (`Open::path`), which is the last of the scope left here.
    pub(super) fn resume_open(&mut self, child: Typed) -> Flow {
        let scopes = &self.annot.scopes;
        let open = scopes.scopes[scopes.current as usize].opens;
        let path = scopes.opens[open as usize].path;
        self.leave_scope();
        let node = self.pop_frame().node;
        self.done(node, child, path)
    }

    /// `Pexp_letmodule` (compiler/ml/typecore.ml:3729): the module with no type
    /// variable of the item in reach (`narrow`), then the body in a scope with it.
    ///
    /// Slots: the level, `TypeVars::global_level`, `TypeVars::narrow`'s mark, and
    /// once the module is done whether it is expansive. State 0 is the module, 1 the
    /// body.
    ///
    /// Declines where it could be typed twice: its binders would be made and
    /// reported twice.
    pub(super) fn enter_let_module(
        &mut self,
        node: ExprIdx,
        parts: &'a (StringLoc, ModExprIdx, ExprIdx),
        walk: Walk,
    ) -> Result<Flow, Stop> {
        if !self.w.speculations.is_empty() || self.w.again_at != NONE {
            return Err(Stop::Declined(Declined::RepeatedField));
        }
        let built = built_module(self.annot.arena, parts.1).map_err(Stop::Declined)?;
        // The body meets a type from outside whatever is expected (`type_exp`,
        // compiler/ml/typecore.ml:2574): a type of the module that would leave is a clash
        // where it arises, and an abbreviation of it is expanded there.
        let walk = match walk.expected {
            Ty(NONE) => walk.expect(super::super::decl::variable(&mut self.annot.c.g)),
            _ => walk,
        };
        self.push_frame(node, FrameKind::LetModule, walk);
        let vars = &mut self.annot.st.vars;
        let slots = [self.annot.c.g.level, vars.global_level, vars.narrow()];
        self.w.values.extend_from_slice(&slots);
        self.open_module_expression(parts.1)?;
        match built {
            Built::Abstract => unreachable!("a module type"),
            Built::Structure(node) => {
                self.enter_structure(node, walk.infer(), true);
                self.next_item()
            }
            Built::Path(lid) => {
                self.annot.scopes.enter();
                self.w.unpublished = true;
                self.annot.c.g.begin_def();
                let scope = self.annot.c.types.add_scope(self.annot.c.g.level);
                let item = self.module_row(&parts.0, NONE, &Attributes::new());
                self.bind_alias(item, &Attributes::new(), lid, scope)?;
                self.close_module(parts.1);
                Ok(self.let_module_body(NONEXPANSIVE))
            }
        }
    }

    /// The module of the innermost `let module` is bound: its body.
    fn let_module_body(&mut self, flags: u32) -> Flow {
        self.set_environment();
        let frame = self.w.frames.len() - 1;
        let open = &mut self.w.frames[frame];
        open.state = 1;
        let (node, walk, base) = (open.node, open.walk, open.base as usize);
        let (global_level, mark) = (self.w.values[base + 1], self.w.values[base + 2]);
        self.annot.st.vars.widen(global_level, mark);
        self.w.values.push(flags);
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_letmodule(parts) = &arena.get_expanded_expr(node).pexp_desc else {
            unreachable!("the frame of a let module");
        };
        self.child(parts.2, walk.expect(walk.expected))
    }

    /// The module or the body of a `let module` is done. A type of the module that would
    /// leave has met the type from outside in the body: `Scoping_let_module` (3748) is
    /// for an expected type that is generic, which no caller gives.
    pub(super) fn resume_let_module(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        if open.state == 0 {
            let arena = self.annot.arena;
            let ExpressionDesc::Pexp_letmodule(parts) =
                &arena.get_expanded_expr(open.node).pexp_desc
            else {
                unreachable!("the frame of a let module");
            };
            self.close_module(parts.1);
            self.annot.scopes.enter();
            self.bind_structure(&parts.0, NONE, &Attributes::new())?;
            return Ok(self.let_module_body(child.flags));
        }
        self.leave_scope();
        let base = open.base as usize;
        let level = self.w.values[base];
        let flags = child.flags & self.w.values[base + 3];
        self.annot.c.g.level = level;
        if self.annot.c.lower(child.ty, level).is_err() {
            let loc = self.location(open.node);
            return Err(self.refuse(ErrorKind::ScopingLetModule, loc, child.ty.0));
        }
        self.pop_frame();
        let ty = child.ty;
        Ok(self.done(open.node, Typed { ty, flags }, NONE))
    }

    /// `type_expression` (compiler/ml/typecore.ml:5184-5209): an expression that is
    /// an item. While warning 109 is on its type is unified with `unit`, which is no
    /// error when it fails, and which settles a variable of an earlier item when it
    /// does not (`let r = ref(None)`, then `Option.getOrThrow(r.contents)`).
    ///
    /// OCaml gives an identifier the type of its declaration again (5204), for the
    /// typed tree. Its row has the declaration, and the type stays the instance.
    ///
    /// `unit` has no parts, so only the head can clash, and OCaml then puts the type
    /// back (compiler/ml/ctype.ml:2437): the head is asked, and a variable alone
    /// is unified. A unification that failed would leave the type linked to `unit`.
    ///
    /// Cost: that of the expression, a head expansion, and for a variable one node and
    /// one unification.
    fn enter_expression_item(
        &mut self,
        node: ExprIdx,
        attributes: &'a Attributes,
    ) -> Result<Flow, Stop> {
        self.w.rows.begin(self.annot.arena);
        self.annot.open_warnings(attributes, Messages::Say)?;
        self.annot.st.vars.reset(self.annot.c.g.level);
        self.annot.c.g.begin_def();
        let walk = self.w.frames.last().expect("the structure's").walk;
        Ok(self.child(node, walk.infer()))
    }

    /// The end of [`Walker::enter_expression_item`].
    fn end_expression_item(&mut self, node: ExprIdx, typed: Typed) -> Result<(), Stop> {
        if self.annot.scopes.warning_sets.on(109) {
            let head = self.head_of(typed.ty);
            if head.tag() == VAR {
                let unit = self.nullary(UNIT);
                self.unify_exp(node, typed.ty, unit)?;
            } else if head.tag() != CONSTR || head.a != UNIT {
                let arena = self.annot.arena;
                let desc = &arena.get_expanded_expr(node).pexp_desc;
                let called = matches!(desc, ExpressionDesc::Pexp_apply(_));
                let loc = self.location(node);
                let scopes = &mut *self.annot.scopes;
                scopes.warn(
                    WarningKind::ToplevelExpression,
                    loc,
                    typed.ty.0,
                    called as u32,
                );
            }
        }
        self.annot.c.g.end_def();
        if typed.flags & NONEXPANSIVE == 0 {
            self.annot.c.generalize_expansive(typed.ty);
        }
        self.annot.c.generalize(typed.ty);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<OpenStructure>(), 64);
        assert_eq!(std::mem::size_of::<crate::tc::unit::Items<'_>>(), 24);
    }
}
