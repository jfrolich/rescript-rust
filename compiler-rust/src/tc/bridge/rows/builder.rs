//! What the expressions and the patterns of a unit are built with (R5c,
//! CHECKER_REWRITE.md 10.24, decision 166).

use super::super::super::foreign::ForeignValue;
use super::super::super::graph::NONE;
use super::super::super::publication::declared_name;
use super::super::super::scope::{Binder, BinderKind, Resolved, ResolvedKind};
use super::super::super::walk::rows::{CallRow, PromiseRow};
use super::super::members::Descriptions;
use super::super::to_old::Externals;
use super::super::types::{Held, Types};
use super::expressions::Task;
use super::patterns::PatTask;
use crate::parse_arena::{ExprIdx, LocIdx, Located, ParseArena, PatIdx};
use crate::types::context::TypeContext;
use crate::types::decl::{ConstructorDescription, LabelDescription, ValueDescription, ValueKind};
use crate::types::env::Env;
use crate::types::path::{NOPOS, Path};
use crate::types::typedtree::{EnvRef, TExprIdx, TPatIdx, TypedArena};
use std::sync::Arc;

/// Made once a unit.
pub(super) struct Builder<'b, 'a> {
    pub(super) ctx: &'a TypeContext,
    pub(super) types: Types<'a>,
    pub(super) held: Held<'a>,
    pub(super) typed: &'b mut TypedArena,
    pub(super) parsed: &'b ParseArena,
    /// The one environment of the unit (decision 164), and its place in `ctx`.
    pub(super) initial: &'b Env,
    pub(super) env: EnvRef,
    pub(super) descriptions: Descriptions<'b>,
    /// The externals of the unit so far, by binder, which rise.
    externals: Vec<(Binder, Arc<ValueDescription>)>,
    /// By row of `ForeignTypes::values`: what [`Builder::value`] gave for it.
    imports: Vec<Option<(Path, Arc<ValueDescription>)>>,
    /// The externals that `async` and `await` call, by `promises::Primitive`.
    pub(super) promises: [Option<Arc<ValueDescription>>; 2],
    /// By row of `Decls::extensions`, once an exception is asked for: the binder of one of the unit or a
    /// predefined one, else [`NONE`], and the description once it is made, with what
    /// `ended` was then.
    pub(super) exceptions: Vec<(u32, u32, Option<Arc<ConstructorDescription>>)>,
    /// How many members of modules that have ended there are. The path of an exception is
    /// another once a module around it has ended. No program is known whose output depends on
    /// it: it keeps the tree from naming an identifier outside the module that binds it.
    pub(super) ended: u32,
    /// Of every identifier that is no external: nobody reads more of it.
    regular: Arc<ValueDescription>,
    /// By binder, for a value or a module of a module that has ended: that module and the
    /// place it has there at run time. Empty for a unit without a module.
    members: Vec<(u32, i32)>,
    /// `Rows::calls` by node; of a node typed twice the last row is last.
    calls: Vec<CallRow>,
    /// `Rows::promises` by node; of a node typed twice the last row is last.
    pub(super) promise_rows: Vec<PromiseRow>,
    /// Scratch of the two loops, empty between uses.
    pub(super) expr_tasks: Vec<Task>,
    pub(super) exprs: Vec<TExprIdx>,
    pub(super) pat_tasks: Vec<PatTask>,
    pub(super) pats: Vec<TPatIdx>,
    /// The place of the `#...t` entered last, as a ghost.
    pub(super) type_pattern: LocIdx,
}

/// `mknoloc`.
pub(super) fn noloc<T>(txt: T) -> Located<T> {
    Located {
        txt,
        loc: LocIdx(0),
    }
}

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// `initial` has every type of the unit. A sort of the calls with a row and one of the
    /// promises, 1 step each, and one fill of a table by type.
    pub(super) fn new(
        (types, held): (Types<'a>, Held<'a>),
        ctx: &'a TypeContext,
        typed: &'b mut TypedArena,
        parsed: &'b ParseArena,
        initial: &'b Env,
    ) -> Builder<'b, 'a> {
        let mut calls = held.w.rows.calls.clone();
        #[cfg(test)]
        calls.iter().for_each(|_| crate::tc::steps::tick());
        calls.sort_by_key(|call| call.node.0);
        let members = match held.w.ended.structures.is_empty() {
            true => 0,
            false => held.scopes.binders.kind.len(),
        };
        let mut promise_rows = held.w.rows.promises.clone();
        #[cfg(test)]
        promise_rows.iter().for_each(|_| crate::tc::steps::tick());
        promise_rows.sort_by_key(|row| row.node.0);
        Builder {
            ctx,
            members: vec![(NONE, NOPOS); members],
            descriptions: Descriptions::new(ctx, initial, types.type_count()),
            types,
            held,
            typed,
            parsed,
            env: ctx.store_typed_env(initial),
            initial,
            externals: Vec::new(),
            exceptions: Vec::new(),
            ended: 0,
            imports: vec![None; held.values.len()],
            promises: [None, None],
            regular: Arc::new(super::regular(ctx.predef_unit())),
            calls,
            promise_rows,
            expr_tasks: Vec::new(),
            exprs: Vec::new(),
            pat_tasks: Vec::new(),
            pats: Vec::new(),
            type_pattern: LocIdx(0),
        }
    }

    /// The external that `binder` is, for the identifiers after it. O(1).
    pub(super) fn declare(&mut self, binder: Binder, value: &ValueDescription) {
        self.externals.push((binder, Arc::new(value.clone())));
    }

    /// `binder` is in `module`, which has ended: from here on it is named through it, also
    /// in the description of an exception. O(1).
    pub(super) fn end_member(&mut self, binder: Binder, module: Binder, position: i32) {
        self.members[binder.0 as usize] = (module.0, position);
        self.ended += 1;
    }

    /// The path of a value, an exception or a module of the unit from where the tree is now:
    /// through the modules around it that have ended. 1 step a module.
    pub(super) fn own_path(&self, binder: Binder) -> Path {
        let (mut at, mut names) = (binder, Vec::new());
        while let Some(&(module, position)) = self.members.get(at.0 as usize)
            && module != NONE
        {
            #[cfg(test)]
            crate::tc::steps::tick();
            names.push((self.types.ident(at), position));
            at = Binder(module);
        }
        let root = Path::pident(self.types.ident(at));
        let names = names.into_iter().rev();
        names.fold(root, |path, (name, position)| {
            Path::pdot_pos(path, name.name(), position)
        })
    }

    /// The place `binder` has in its module, which has ended. O(1).
    pub(super) fn position(&self, binder: Binder) -> i32 {
        self.members[binder.0 as usize].1
    }

    /// The path of the module `instance` as it is written, when that starts at an alias of
    /// the unit. [`Builder::own_path`] of the alias and 1 step a module behind it, of which
    /// one of another unit has no known place (`Publisher::module_components`).
    pub(super) fn through_alias(&self, instance: u32) -> Option<Path> {
        if instance == NONE {
            return None;
        }
        let instances = &self.held.foreign.instances;
        let mut names = Vec::new();
        let mut row = instances.modules[instances.instances[instance as usize].module as usize];
        while row.parent != NONE {
            #[cfg(test)]
            crate::tc::steps::tick();
            names.push(row);
            row = instances.modules[row.parent as usize];
        }
        if row.unit != NONE {
            return None;
        }
        let root = self.own_path(Binder(row.item));
        let names = names.into_iter().rev();
        Some(names.fold(root, |path, row| match row.unit {
            NONE => {
                let binder = Binder(row.item);
                Path::pdot_pos(path, self.types.ident(binder).name(), self.position(binder))
            }
            unit => {
                let segment = &*self.held.scopes.units[unit as usize].segment;
                let own = segment.signature.modules[row.item as usize].path;
                Path::pdot_pos(path, declared_name(segment, own), NOPOS)
            }
        }))
    }

    /// The path of an `open`, row `at` of `Scopes::paths`: as the checker resolved it,
    /// through the open it was found by. 1 step a component, and one binary search.
    pub(super) fn open_path(&self, at: u32) -> Path {
        super::open_path(self.held.scopes, at, |binder| self.types.ident(binder))
    }

    /// The type index a member belongs to and its place there. O(1).
    pub(super) fn owner(&self, member: u32) -> (u32, u32) {
        self.types.place_of(self.held.decls, member)
    }

    /// `Descriptions::constructor` of a member, or [`Builder::exception`].
    pub(super) fn constructor(&mut self, member: u32) -> Arc<ConstructorDescription> {
        if self.held.decls.is_extension(member) {
            return self.exception(member);
        }
        let (owner, position) = self.owner(member);
        self.constructor_of(owner, position)
    }

    pub(super) fn constructor_of(
        &mut self,
        owner: u32,
        position: u32,
    ) -> Arc<ConstructorDescription> {
        let path = self.types.path(owner);
        self.descriptions.constructor(owner, path, position).clone()
    }

    /// The constructor whose inline record the type `owner` is, if it is one. A binary
    /// search.
    pub(super) fn inline(&mut self, owner: u32) -> Option<Arc<ConstructorDescription>> {
        let member = self.held.decls.constructor_of(owner)?;
        Some(self.constructor(member))
    }

    /// `Descriptions::label` of a member.
    pub(super) fn label(&mut self, member: u32) -> Arc<LabelDescription> {
        let (owner, position) = self.owner(member);
        let path = self.types.path(owner);
        let constructor = self.inline(owner);
        let inline = constructor.as_deref();
        self.descriptions
            .label(owner, path, position, inline)
            .clone()
    }

    /// The value an identifier stands for. No name is looked up: the checker has resolved
    /// it (decision 179). O(1); a value of the unit `Builder::own_path`, an external of it
    /// one binary search, a value of
    /// another unit [`Builder::import`] once.
    pub(super) fn value(&mut self, resolved: Resolved) -> (Path, Arc<ValueDescription>) {
        match resolved.kind() {
            ResolvedKind::Binder(binder) => {
                let path = self.own_path(binder);
                let kind = self.held.scopes.binders.kind[binder.0 as usize];
                match kind {
                    BinderKind::External => {}
                    BinderKind::Let
                    | BinderKind::Variable
                    | BinderKind::Index
                    | BinderKind::Alias
                    | BinderKind::RelativeExternal => return (path, self.regular.clone()),
                    BinderKind::Type
                    | BinderKind::Constructor
                    | BinderKind::Extension
                    | BinderKind::ExtensionName
                    | BinderKind::Label
                    | BinderKind::Module
                    | BinderKind::ModuleAlias
                    | BinderKind::ModuleType
                    | BinderKind::ModuleTypeName
                    | BinderKind::FunctorParameter => unreachable!("{kind:?} is no value"),
                }
                let at = self
                    .externals
                    .binary_search_by_key(&binder.0, |row| row.0.0);
                let at = at.expect("an external is declared before its uses");
                (path, self.externals[at].1.clone())
            }
            ResolvedKind::Import(row) => {
                if let Some(known) = &self.imports[row as usize] {
                    return known.clone();
                }
                let made = self.import(self.held.values[row as usize]);
                self.imports[row as usize] = Some(made.clone());
                made
            }
            ResolvedKind::Unit(_) => unreachable!("a unit is no value"),
        }
    }

    /// A value of another unit: the path it is found by, and of an external what the
    /// lowering reads, its declared type and its primitive. `Types::value_path`; for an
    /// external O(its description) and `Types::convert`.
    fn import(&mut self, row: ForeignValue) -> (Path, Arc<ValueDescription>) {
        let path = self.types.value_path(row);
        let scopes = self.held.scopes;
        let (unit, value) = scopes.imported_value(row.member);
        let segment = &*scopes.units[unit as usize].segment;
        let primitive = segment.signature.values[value as usize].primitive;
        if primitive == NONE {
            return (path, self.regular.clone());
        }
        let ty = self.held.w.schemes[row.scheme as usize].ty;
        let primitive = Externals::new(segment).primitive(primitive);
        let declared = ValueDescription {
            val_kind: ValueKind::ValPrim(Arc::new(primitive)),
            ..super::regular(self.types.convert(ty))
        };
        (path, Arc::new(declared))
    }

    /// An identifier the bridge made.
    pub(super) fn made(&self) -> Arc<ValueDescription> {
        debug_assert!(matches!(self.regular.val_kind, ValueKind::ValReg));
        self.regular.clone()
    }

    /// The row of a call whose arguments moved. A binary search.
    pub(super) fn call(&self, node: ExprIdx) -> Option<CallRow> {
        let end = self.calls.partition_point(|call| call.node.0 <= node.0);
        let last = self.calls[..end].last()?;
        (last.node == node).then_some(*last)
    }

    /// The root in the pool of a pattern the walk typed. O(1).
    pub(super) fn root(&self, pattern: PatIdx) -> u32 {
        let root = self.held.w.rows.pats[pattern.0 as usize].pat;
        debug_assert_ne!(root, NONE);
        root
    }
}
