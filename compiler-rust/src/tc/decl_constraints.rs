//! Step 18 of a group of type declarations (CHECKER_REWRITE 10.3, 10.21):
//! every use of a constructor whose declared parameters are not distinct
//! variables has arguments that are an instance of them
//! (`check_constraints`, compiler/ml/typedecl.ml:801-893). (R5a-8)
//!
//! OCaml makes an instance of the parameters of every constructor it meets,
//! unifies it with the use and looks whether a variable of the use was bound.
//! Here a constructor with `expand::PLAIN_PARAMS`, which any arguments
//! satisfy, costs the load of that flag, and the arguments of any other are
//! matched against the declared parameters themselves: a type of the
//! parameters stands for what it meets first, and has to be equal to what it
//! meets again. No instance is made and nothing is bound.

use super::{Declined, Stop};
use super::decl::{
    DeclErrorKind, Decls, LabelOrigin, MEMBER_FIELDS, capture_manifest, shape_of_params, variable,
};
use super::expand::{ABBREV, ALIAS, CLASHES, ExpandMode, PLAIN_PARAMS, PRIVATE};
use super::graph::{ARROW, CONSTR, GENERIC, NONE, Node, Ty, VAR};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::unify::{Checker, Clash};
use super::walk::typetexp::Annot;
use crate::parse_arena::CoreTypeIdx;
use crate::parser::ast::{ConstructorArguments, LabelDeclaration, TypeDeclaration, TypeKind};

/// A use of a constructor without `expand::PLAIN_PARAMS`, and the location
/// of the member or manifest it is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ConstrainedUse {
    pub ty: Ty,
    pub loc: u32,
}

/// Bit of an entry of [`Constraints::work`]: the use's arguments are done.
const DONE: u32 = 1 << 31;

/// What `Decls::reaches_itself` has to do with a type: visit it, expand it
/// after its arguments, or leave it.
const ENTER: u32 = 0;
const EXPAND: u32 = 1;
const LEAVE: u32 = 2;

/// Scratch of step 18, emptied where it is used.
#[derive(Default)]
pub struct Constraints {
    /// The uses of the declaration under way, in the order OCaml meets them.
    uses: Vec<ConstrainedUse>,
    /// Types still to visit.
    work: Vec<Ty>,
    /// Arguments still to match, each with the type of the parameters.
    pairs: Vec<[Ty; 2]>,
    /// What the types of the parameters met so far stand for.
    bound: Vec<Ty>,
    /// The variables that stand for a binder's (`instance_poly`); not read.
    univars: Vec<Ty>,
    /// The declaration under way has a universal variable outside its binder.
    escaped: bool,
    /// By declaration of the group: how far [`Decls::settle_parameters`] is.
    settling: Vec<Settling>,
    /// The declarations under way there, each needed by the one before it.
    under_way: Vec<UnderWay>,
    /// A parameter or an argument is an object or a variant, which
    /// [`Decls::matches_params`] does not compare: a use that fails there may be
    /// an instance.
    unplaced: Option<Declined>,
}

/// How far [`Decls::settle_parameters`] is with a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Settling {
    New,
    UnderWay,
    /// Its projection is installed: a use of it costs its parts alone. Or it
    /// leads back to itself, and stays as it is.
    Done,
}

/// A declaration whose uses, `first..end` of [`Constraints::bound`], need
/// others that are settled first.
#[derive(Clone, Copy, Debug)]
struct UnderWay {
    type_index: u32,
    first: u32,
    next: u32,
    end: u32,
}

impl Constraints {
    /// Every table as text.
    #[cfg(test)]
    pub(super) fn contents(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?} {} {:?} {:?}",
            self.uses,
            self.work,
            self.pairs,
            self.bound,
            self.univars,
            self.escaped,
            self.settling,
            self.under_way
        )
    }

    /// O(1) a pool. The pattern names every field, as that of
    /// [`Decls::reset`].
    pub(super) fn reset(&mut self) {
        let Constraints {
            uses,
            work,
            pairs,
            bound,
            univars,
            escaped,
            settling,
            under_way,
            unplaced,
        } = self;
        uses.clear();
        work.clear();
        pairs.clear();
        bound.clear();
        univars.clear();
        *escaped = false;
        settling.clear();
        under_way.clear();
        *unplaced = None;
    }
}

/// `get_loc` (compiler/ml/typedecl.ml:829-833): the type of a label as it is written;
/// a spread one has no place here. O(1).
fn label_loc(annot: &Annot<'_>, labels: &[LabelDeclaration], origin: LabelOrigin) -> u32 {
    match origin {
        LabelOrigin::Written(at) => {
            let ty = labels[at as usize].pld_type;
            annot.arena.get_core_type(ty).ptyp_loc.0
        }
        LabelOrigin::Own(..)
        | LabelOrigin::Published(..)
        | LabelOrigin::Kept(_)
        | LabelOrigin::Inline(..) => NONE,
    }
}

impl Decls {
    /// The uses of the group's abbreviations inside the parameters of the
    /// group, each unified with an instance of its declaration, and what a
    /// parameter is then written back. OCaml's checks expand such a use, which
    /// binds its variables (`subst`, compiler/ml/ctype.ml:1129-1130) and those
    /// of the declaration with them: after `type rec t0<'p> = int constraint
    /// 'p = t1<'x> and t1<'p> = int constraint 'p = int` the parameter of `t0`
    /// is `t1<int>`. Step 18 comes first: a member that is such a use is no
    /// instance before. A use that clashes stays as it is, with [`CLASHES`], and
    /// one of a type in its own parameters stays too.
    ///
    /// The manifest was read before ([`Decls::install`]), for the checks. A
    /// variable that is bound here stands in it too, so that of a declaration
    /// with one is read again, and its parts are built again; else the body
    /// would have a variable that no argument gives, and a use would be equal
    /// to every type. `Stop::Error` when what is bound leads back to the type.
    ///
    /// A declaration is settled after those its uses need, and then read again
    /// at once with its projection installed, so a use of it does not go
    /// through what it needs in turn. One that leads back to itself
    /// ([`Decls::leads_back`]) is left as it was written: each use of it
    /// unifies the parameters, as OCaml's do, which binds what is bound here.
    ///
    /// Two loads for a unit without a constrained declaration. Else 1 step a
    /// node of the parameters, and [`Annot::settle`] a use; and for a
    /// declaration with one the cost of [`super::decl::capture_manifest`] and
    /// [`Decls::rebuild_parts`].
    pub(super) fn settle_parameters(&mut self, annot: &mut Annot<'_>) -> Result<(), Stop> {
        if annot.st.declared.nodes.is_empty() {
            return Ok(());
        }
        annot.c.types.unifies_params = true;
        self.constraints.settling.clear();
        self.constraints
            .settling
            .resize(self.group_len as usize, Settling::New);
        let level = std::mem::replace(&mut annot.c.g.level, GENERIC);
        let result = self.settle_group(annot);
        annot.c.g.level = level;
        self.constraints.under_way.clear();
        self.constraints.bound.clear();
        result
    }

    /// [`Decls::holds_itself`] of each declaration of the group that leads
    /// back to itself: `Stop::Error` for one that does. Before any other check
    /// expands them, which could go on for ever. Two loads for a unit without a
    /// constrained declaration, else 1 step a declaration and the walks.
    pub(super) fn check_loops(&mut self, annot: &mut Annot<'_>) -> Result<(), Stop> {
        if annot.st.declared.nodes.is_empty() {
            return Ok(());
        }
        let unifies = std::mem::replace(&mut annot.c.types.unifies_params, true);
        let level = std::mem::replace(&mut annot.c.g.level, GENERIC);
        let mut group = self.group..self.group + self.group_len;
        let found = group.any(|type_index| {
            #[cfg(test)]
            super::steps::tick();
            self.leads_back(type_index) && self.holds_itself(annot.c, type_index)
        });
        annot.c.g.level = level;
        annot.c.types.unifies_params = unifies;
        if found { Err(Stop::Error) } else { Ok(()) }
    }

    /// `check_well_founded_decl` (compiler/ml/typedecl.ml:933-1003) of a
    /// declaration whose parameters lead back to it: whether a parameter or
    /// the manifest has a type that holds itself, once expanded. The parts
    /// ([`Decls::build_parts`]) do not tell: an expansion binds the variables
    /// of its arguments, to the type it is of among others.
    ///
    /// OCaml visits the arguments of a type of the group, then its expansion;
    /// of an abbreviation of an earlier one the expansion decides. A clash ends
    /// the walk of a parameter, without an answer. What is done is not visited
    /// again, though a later expansion can have bound a variable of it.
    ///
    /// 2 steps a type and the expansions, on a stack; ends, since a type under
    /// way is not entered again.
    #[cold]
    fn holds_itself(&mut self, c: &mut Checker, type_index: u32) -> bool {
        let row = self.rows[type_index as usize];
        let params = row.params as usize..row.params as usize + usize::from(row.arity);
        let trace = c.trace.len();
        let whole = c.g.speculate();
        let mut found = false;
        for at in params.start..=params.end {
            let root = if at == params.end {
                row.manifest
            } else {
                self.params[at]
            };
            if root.0 == NONE {
                continue;
            }
            let token = c.g.speculate();
            match self.reaches_itself(c, root) {
                Ok(answer) => {
                    c.g.keep(token);
                    found = answer;
                }
                Err(Clash) => {
                    c.restore(token);
                    c.cleanup_abbrev();
                }
            }
            if found {
                break;
            }
        }
        c.restore(whole);
        c.trace.truncate(trace);
        c.cleanup_abbrev();
        found
    }

    /// The walk of [`Decls::holds_itself`] from one type.
    fn reaches_itself(&mut self, c: &mut Checker, root: Ty) -> Result<bool, Clash> {
        let open = self.marks(2);
        let done = open + 1;
        let mut stack = std::mem::take(&mut self.constraints.pairs);
        stack.clear();
        stack.push([root, Ty(ENTER)]);
        let mut result = Ok(false);
        while let Some([ty, Ty(stage)]) =
            stack.pop().or_else(|| Some([self.next_below()?, Ty(ENTER)]))
        {
            #[cfg(test)]
            super::steps::tick();
            if stage == LEAVE {
                *self.mark(c, ty) = done;
                continue;
            }
            if stage == EXPAND {
                stack.push([ty, Ty(LEAVE)]);
                let head = c.g.repr(ty);
                match c.expand_once(head, ExpandMode::Opt) {
                    Ok(Ty(NONE)) => {}
                    Ok(next) => stack.push([next, Ty(ENTER)]),
                    Err(Clash) => {
                        result = Err(Clash);
                        break;
                    }
                }
                continue;
            }
            let ty = c.g.repr(ty);
            let mark = *self.mark(c, ty);
            if mark == open {
                result = Ok(true);
                break;
            }
            let node = c.g.nodes[ty.0 as usize];
            if mark == done || node.tag() == VAR {
                continue;
            }
            // `rec_ok` (953-957): nothing is above what is below a row.
            if c.breaks_cycles(node) {
                *self.mark(c, ty) = done;
                self.push_below_row(c, node);
                continue;
            }
            *self.mark(c, ty) = open;
            let expands = node.tag() == CONSTR
                && c.types.info(node.a).flags & (ABBREV | PRIVATE | ALIAS) != 0;
            stack.push([ty, Ty(if expands { EXPAND } else { LEAVE })]);
            if expands && !(self.group..self.group + self.group_len).contains(&node.a) {
                continue;
            }
            let children = stack.len();
            let mut at = 0;
            while let Some(child) = c.child(node, at) {
                stack.push([child, Ty(ENTER)]);
                at += 1;
            }
            stack[children..].reverse();
        }
        while self.next_below().is_some() {}
        stack.clear();
        self.constraints.pairs = stack;
        result
    }

    /// The loop of [`Decls::settle_parameters`], which states its cost.
    fn settle_group(&mut self, annot: &mut Annot<'_>) -> Result<(), Stop> {
        for type_index in self.group..self.group + self.group_len {
            self.settle_later(annot.c, type_index);
            while let Some(top) = self.constraints.under_way.last_mut() {
                #[cfg(test)]
                super::steps::tick();
                if top.next == top.end {
                    self.settle_uses(annot)?;
                    continue;
                }
                let ty = self.constraints.bound[top.next as usize];
                top.next += 1;
                let ty = annot.c.g.repr(ty);
                let used = annot.c.g.nodes[ty.0 as usize].a;
                match self.constraints.settling[(used - self.group) as usize] {
                    Settling::New => self.settle_later(annot.c, used),
                    Settling::UnderWay => unreachable!("one that leads back is not settled"),
                    Settling::Done => {}
                }
            }
        }
        Ok(())
    }

    /// Declaration `type_index`, unless it was met, joins those under way, with
    /// the uses of the group's abbreviations in its parameters, each after
    /// those in its arguments: a use of one that clashes clashes too. 1 step a
    /// node of them and one a use. Nothing for one that leads back to itself.
    fn settle_later(&mut self, c: &mut Checker, type_index: u32) {
        let at = (type_index - self.group) as usize;
        if self.constraints.settling[at] != Settling::New {
            return;
        }
        if self.leads_back(type_index) {
            self.constraints.settling[at] = Settling::Done;
            return;
        }
        self.constraints.settling[at] = Settling::UnderWay;
        let first = self.constraints.bound.len() as u32;
        if c.types.info(type_index).reserved & PLAIN_PARAMS == 0 {
            let row = self.rows[type_index as usize];
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            let met = self.marks(1);
            self.constraints.work.clear();
            self.constraints
                .work
                .extend(self.params[params].iter().rev());
            while let Some(ty) = self.constraints.work.pop() {
                #[cfg(test)]
                super::steps::tick();
                if ty.0 & DONE != 0 {
                    self.constraints.bound.push(Ty(ty.0 & !DONE));
                    continue;
                }
                let ty = c.g.repr(ty);
                if std::mem::replace(self.mark(c, ty), met) == met {
                    continue;
                }
                let node = c.g.nodes[ty.0 as usize];
                if self.unifies(c, type_index, node) {
                    self.constraints.work.push(Ty(ty.0 | DONE));
                }
                let mut at = 0;
                while let Some(child) = c.child(node, at) {
                    self.constraints.work.push(child);
                    at += 1;
                }
            }
        }
        let end = self.constraints.bound.len() as u32;
        self.constraints.under_way.push(UnderWay {
            type_index,
            first,
            next: first,
            end,
        });
    }

    /// O(1): whether `node`, in the parameters of `type_index`, is a use of
    /// another abbreviation of the group that unifies its parameters.
    fn unifies(&self, c: &Checker, type_index: u32, node: Node) -> bool {
        if node.tag() != CONSTR
            || node.a == type_index
            || !(self.group..self.group + self.group_len).contains(&node.a)
        {
            return false;
        }
        let info = c.types.info(node.a);
        info.reserved & PLAIN_PARAMS == 0 && info.flags & (ABBREV | PRIVATE) != 0
    }

    /// The uses of the last declaration under way, each unified with an
    /// instance of its declaration: those they need are settled. Its manifest
    /// is read again when that bound something, and it is done.
    fn settle_uses(&mut self, annot: &mut Annot<'_>) -> Result<(), Stop> {
        let UnderWay {
            type_index,
            first,
            end,
            ..
        } = self.constraints.under_way.pop().expect("one under way");
        let mut changed = false;
        for at in first..end {
            let ty = annot.c.g.repr(self.constraints.bound[at as usize]);
            let node = annot.c.g.nodes[ty.0 as usize];
            // An earlier one can have linked it to another type.
            if !self.unifies(annot.c, type_index, node) {
                continue;
            }
            match annot.settle(node) {
                Ok(bound) => changed |= bound,
                Err(Clash) => {
                    annot.c.g.nodes[ty.0 as usize].head |= CLASHES;
                    changed = true;
                }
            }
        }
        self.constraints.bound.truncate(first as usize);
        if changed {
            let row = self.rows[type_index as usize];
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            if let (_, Some(bits)) = shape_of_params(annot.c, &self.params[params]) {
                annot.c.types.set_constrained(type_index, bits);
            }
            annot.st.declared.read_again(type_index);
            self.read_settled(annot.c, type_index)?;
        }
        self.constraints.settling[(type_index - self.group) as usize] = Settling::Done;
        self.install_projection(annot.c, type_index);
        Ok(())
    }

    /// The manifest of a declaration is read again and its parts are built
    /// again. The cost of [`super::decl::capture_manifest`] and
    /// [`Decls::rebuild_parts`].
    fn read_settled(&mut self, c: &mut Checker, type_index: u32) -> Result<(), Stop> {
        // The memos have what the manifest was.
        c.cleanup_abbrev();
        let row = self.rows[type_index as usize];
        if row.manifest.0 != NONE {
            let params = row.params as usize..row.params as usize + usize::from(row.arity);
            let slot = c.types.info(type_index).manifest;
            capture_manifest(c, &self.params[params], row.manifest, slot);
        }
        c.types.mark_rows(
            type_index as usize..type_index as usize + 1,
            &c.g.template_nodes,
            &c.g.template_lists,
            &c.g.template_pools,
            &c.extras.descriptors,
        );
        self.rebuild_parts(c, type_index)
    }

    /// `check_constraints` of each declaration of the group in order
    /// (compiler/ml/typedecl.ml:833-893, called at 1654): its members, then
    /// its manifest. `Stop::Error` with [`DeclErrorKind::ConstraintFailed`]:
    /// the first use OCaml finds, and a new instance of its declaration.
    ///
    /// A universal variable can be outside its binder, through an alias of a
    /// use that drops it (`{m: 'u. (t<'u> as 'x), n: 'x}` with `type t<'p> =
    /// int`). A use of any type can fail then ([`escapes`]).
    ///
    /// Cost: two loads for a unit without a constrained declaration and
    /// without a polymorphic field. Else 1
    /// step a node of each declaration's types, and [`Decls::matches_params`]
    /// a use of a constrained constructor.
    pub(super) fn check_constraints(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        if annot.st.declared.nodes.is_empty() && annot.c.extras.descriptors.is_empty() {
            return Ok(());
        }
        // `backtrack` of each `matches` (compiler/ml/ctype.ml:3174): an
        // expansion of a declaration of the group unifies.
        let token = annot.c.g.speculate();
        self.constraints.unplaced = None;
        let failed = self.constraints_of_group(annot, group);
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        if let Some(reason) = self.constraints.unplaced {
            return Err(Stop::Declined(reason));
        }
        match failed {
            Some(ConstrainedUse { ty, loc }) => {
                let kind = DeclErrorKind::ConstraintFailed;
                let type_index = annot.c.g.nodes[ty.0 as usize].a;
                let declared = declared_instance(annot, type_index);
                Err(self.refuse(kind, loc, ty, declared))
            }
            None => Ok(()),
        }
    }

    /// The loop of [`Decls::check_constraints`], which states its cost: the
    /// use that fails.
    fn constraints_of_group(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Option<ConstrainedUse> {
        for (at, declaration) in group.iter().enumerate() {
            self.constraints.escaped = false;
            self.uses_of_constrained(annot, self.group + at as u32, declaration);
            if self.constraints.escaped {
                // Every use now, of a plain type too.
                self.uses_of_constrained(annot, self.group + at as u32, declaration);
            }
            // The last first: what a use below another expands to is then
            // known when the other is matched. The first that fails is
            // OCaml's.
            let mut failed = None;
            for at in (0..self.constraints.uses.len()).rev() {
                let used = self.constraints.uses[at];
                if self.constraints.escaped && escapes(annot, used.ty)
                    || !self.matches_params(annot, used.ty)
                {
                    failed = Some(used);
                }
            }
            if failed.is_some() {
                return failed;
            }
        }
        None
    }

    /// [`Constraints::uses`] of declaration `type_index`: the types of its
    /// members as they stand in `declaration`, then its manifest, each node
    /// once a declaration (`visited`, 834) and marked with the last
    /// [`Decls::marks`]. 1 step a node, and the copy of a polymorphic type's
    /// body (`instance_poly`, 822-824).
    fn uses_of_constrained(
        &mut self,
        annot: &mut Annot<'_>,
        type_index: u32,
        declaration: &TypeDeclaration,
    ) {
        self.constraints.uses.clear();
        let met = self.marks(1);
        let row = self.rows[type_index as usize];
        let mut next = self.types_of(row).start;
        let loc = |annot: &Annot<'_>, ty: CoreTypeIdx| annot.arena.get_core_type(ty).ptyp_loc.0;
        let member = |decls: &mut Decls, annot: &mut Annot<'_>, next: &mut usize, loc: u32| {
            let ty = decls.types[*next];
            *next += 1;
            decls.uses_in(annot, ty, loc, met);
        };
        match &declaration.ptype_kind {
            TypeKind::Ptype_record(labels) => {
                for position in 0..row.member_len {
                    let loc = label_loc(annot, labels, self.origin(type_index, position));
                    member(self, annot, &mut next, loc);
                }
            }
            // The types of a constructor a spread gives were checked with its own variant.
            TypeKind::Ptype_variant(constructors) => {
                for position in 0..row.member_len {
                    let LabelOrigin::Written(written) = self.origin(type_index, position) else {
                        continue;
                    };
                    let at = row.members + position;
                    let constructor = &constructors[written as usize];
                    next = self.members[at as usize].types as usize;
                    match &constructor.pcd_args {
                        ConstructorArguments::Pcstr_tuple(arguments) => {
                            for &argument in arguments {
                                member(self, annot, &mut next, loc(annot, argument));
                            }
                        }
                        ConstructorArguments::Pcstr_record(labels) => {
                            let row = self.members[at as usize];
                            if row.flags & MEMBER_FIELDS == 0 {
                                // An object (872-879).
                                member(self, annot, &mut next, loc(annot, labels[0].pld_type));
                            } else {
                                for position in 0..row.types().len() as u32 {
                                    let origin = self.field_origin(at, position);
                                    member(self, annot, &mut next, label_loc(annot, labels, origin));
                                }
                            }
                        }
                    }
                    if let Some(result) = constructor.pcd_res {
                        member(self, annot, &mut next, loc(annot, result));
                    }
                }
            }
            TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
        }
        // OCaml asks no manifest of a group with a record that is an object
        // (`type_record_as_object`, 888), also not those of the other types.
        if let Some(written) = declaration.ptype_manifest
            && !self.record_as_object
        {
            self.uses_in(annot, row.manifest, loc(annot, written), met);
        }
    }

    /// `check_constraints_rec` (806-826) without its test: the uses below
    /// `root`, written at `loc`, that no walk with the mark `met` has met, parents before
    /// children and those in order. 1 step a node.
    fn uses_in(&mut self, annot: &mut Annot<'_>, root: Ty, loc: u32, met: u32) {
        self.constraints.work.push(root);
        while let Some(ty) = self.constraints.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = annot.c.g.repr(ty);
            if std::mem::replace(self.mark(annot.c, ty), met) == met {
                continue;
            }
            let node = annot.c.g.nodes[ty.0 as usize];
            if binds_variables(annot.c, node) {
                let univars = &mut self.constraints.univars;
                univars.clear();
                let body = annot.c.instance_poly(false, false, ty, univars);
                self.constraints.work.push(body);
                continue;
            }
            if node.tag() == CONSTR
                && (annot.c.types.info(node.a).reserved & PLAIN_PARAMS == 0
                    || self.constraints.escaped)
                && !self.is_left_over(annot.c, node)
            {
                self.constraints.uses.push(ConstrainedUse { ty, loc });
            }
            self.constraints.escaped |= node.head & EXTENDED != 0
                && matches!(
                    annot.c.extras.descriptors[node.a as usize],
                    ExtraDescriptor::Univar(_)
                );
            let first = self.constraints.work.len();
            let mut at = 0;
            while let Some(child) = annot.c.child(node, at) {
                self.constraints.work.push(child);
                at += 1;
            }
            self.constraints.work[first..].reverse();
        }
    }

    /// Whether a use of an earlier type that names itself in a constraint has
    /// a variable where the parameter is a type: no such use is written, since the
    /// annotation binds the variable. It is what the constraint left
    /// (`Decls::push_arguments`), where OCaml has a type that holds itself and
    /// so is an instance. O(1) for a plain type, else 1 step an argument.
    fn is_left_over(&self, c: &mut Checker, node: Node) -> bool {
        if c.types.info(node.a).reserved & PLAIN_PARAMS != 0
            || node.a >= self.group
            || !self.names_itself(node.a)
        {
            return false;
        }
        (0..node.arity()).any(|at| {
            #[cfg(test)]
            super::steps::tick();
            let argument = c.g.lists[(node.b + 1 + at) as usize];
            let argument = c.g.repr(argument);
            c.types.constrained(node.a, at) && c.g.nodes[argument.0 as usize].tag() == VAR
        })
    }

    /// `Ctype.matches env ty ty'` (compiler/ml/ctype.ml:3163-3175) for a use
    /// `ty` and an instance `ty'` of its declaration: whether its arguments
    /// are the declared parameters with a type for each variable. The
    /// arguments in order and the types below them in order, as `unify` goes
    /// (3135-3141 of `rigidify`: the variables of `ty` stay what they are, so
    /// only those of the declaration can stand for something).
    ///
    /// An abbreviation whose parameters lead back to it is unified as
    /// OCaml does it ([`Checker::matches`]): the copy of the parameters that
    /// its expansion makes has the use itself there (`find_repr`, 778-782), and
    /// the use in the parameters has arguments that nothing has checked.
    ///
    /// Cost: 1 step a node of the parameters, with its expansion and the
    /// argument's; and `Checker::equal` for a node of them that is met again.
    /// For one that leads back the cost of `matches`.
    fn matches_params(&mut self, annot: &mut Annot<'_>, ty: Ty) -> bool {
        let node = annot.c.g.nodes[ty.0 as usize];
        if annot.c.types.info(node.a).reserved & PLAIN_PARAMS != 0 {
            return true;
        }
        let first = annot.st.declared.of[node.a as usize];
        if self.leads_back(node.a) {
            let declared = declared_instance(annot, node.a);
            return annot.c.matches(ty, declared);
        }
        self.constraints.bound.clear();
        self.constraints.pairs.clear();
        for at in (0..node.arity()).rev() {
            #[cfg(test)]
            super::steps::tick();
            let argument = annot.c.g.lists[(node.b + 1 + at) as usize];
            let param = annot.st.declared.nodes[(first + at) as usize];
            self.constraints.pairs.push([argument, param]);
        }
        // The marks are consecutive: the node of `bound[i]` has `base + i`.
        let base = self.marks(1);
        self.constraints.bound.push(ty);
        while let Some([argument, param]) = self.constraints.pairs.pop() {
            #[cfg(test)]
            super::steps::tick();
            let param = annot.c.g.repr(param);
            let declared = annot.c.g.nodes[param.0 as usize];
            let mark = *self.mark(annot.c, param);
            let met = mark.checked_sub(base).filter(|&at| at != 0);
            if let Some(&other) = met.and_then(|at| self.constraints.bound.get(at as usize)) {
                if !annot.c.equal(false, &[other], &[argument]) {
                    return false;
                }
                continue;
            }
            *self.mark(annot.c, param) = self.marks(1);
            self.constraints.bound.push(argument);
            if declared.tag() == VAR {
                continue;
            }
            let Some([argument, param]) = expanded(annot.c, argument, param) else {
                return false;
            };
            let left = annot.c.g.nodes[argument.0 as usize];
            let right = annot.c.g.nodes[param.0 as usize];
            if right.tag() == VAR {
                // An abbreviation that is one of its arguments.
                self.constraints.pairs.push([argument, param]);
                continue;
            }
            let unplaced = annot.c.unplaced(right).or(annot.c.unplaced(left));
            if unplaced.is_some() {
                self.constraints.unplaced = unplaced;
                return false;
            }
            if !same_head(annot.c, left, right) {
                return false;
            }
            let below = self.constraints.pairs.len();
            let mut at = 0;
            while let Some((argument, param)) = annot.c.child(left, at).zip(annot.c.child(right, at)) {
                self.constraints.pairs.push([argument, param]);
                at += 1;
            }
            self.constraints.pairs[below..].reverse();
        }
        true
    }
}

/// Whether a use has no instance of its declaration because a universal
/// variable stands in an argument outside its binder: no variable can be bound
/// to it (`occur_univar`, compiler/ml/ctype.ml:1570-1615). OCaml's own test,
/// the unification. Its cost, twice the parameters, and what it undoes.
#[cold]
fn escapes(annot: &mut Annot<'_>, ty: Ty) -> bool {
    let token = annot.c.g.speculate();
    let type_index = annot.c.g.nodes[ty.0 as usize].a;
    let declared = declared_instance(annot, type_index);
    let escapes = annot.c.unify(ty, declared).is_err();
    annot.c.restore(token);
    escapes
}

/// Both types with their heads expanded, or `None` when an expansion has a
/// clash: a use inside one is no instance of its declaration. The cost of
/// the expansions.
fn expanded(c: &mut Checker, argument: Ty, param: Ty) -> Option<[Ty; 2]> {
    let argument = c.expand_head(argument, ExpandMode::Unif).ok()?;
    let param = c.expand_head(param, ExpandMode::Unif).ok()?;
    Some([argument, param])
}

/// Whether two types that are no variables have one constructor, or are
/// tuples of one length, or arrows of one length whose labels match. 1 step
/// a parameter of an arrow. Not asked of an object or a variant, whose parts
/// have no place of their own (`Checker::unplaced`).
pub(super) fn same_head(c: &Checker, left: Node, right: Node) -> bool {
    let kind = |node: Node| (node.tag(), node.arity(), node.head & EXTENDED);
    if kind(left) != kind(right) {
        return false;
    }
    match left.tag() {
        CONSTR => left.a == right.a,
        ARROW => (0..left.arity()).all(|at| {
            #[cfg(test)]
            super::steps::tick();
            let label = |node: Node| c.g.params[(node.b + at) as usize].label;
            c.labels_match(label(left), label(right))
        }),
        _ => true,
    }
}

/// A new constructor node over an instance of its declared parameters:
/// `newconstr path args'` after `enforce_constraints` (811-815). The cost of
/// the instance.
pub(super) fn declared_instance(annot: &mut Annot<'_>, type_index: u32) -> Ty {
    let mark = annot.st.values.len();
    let info = annot.c.types.info(type_index);
    if info.reserved & PLAIN_PARAMS == 0 {
        annot.instance_params(type_index);
    } else {
        for _ in 0..info.arity {
            #[cfg(test)]
            super::steps::tick();
            let param = variable(&mut annot.c.g);
            annot.st.values.push(param);
        }
    }
    let b = annot.c.g.lists.len() as u32;
    annot.c.g.lists.push(Ty(NONE));
    let params = &annot.st.values[mark..];
    annot.c.g.lists.extend_from_slice(params);
    annot.st.values.truncate(mark);
    let level = annot.c.g.level;
    annot.c.g.push(Node {
        head: CONSTR | u32::from(info.arity) << 8,
        level,
        a: type_index,
        b,
    })
}

/// O(1): the node is a polymorphic type (`Tpoly`).
pub(super) fn is_polymorphic(c: &Checker, node: Node) -> bool {
    node.head & EXTENDED != 0 && c.extras.descriptors[node.a as usize] == ExtraDescriptor::Poly
}

/// O(1): the node is a polymorphic type with a variable of its own. A field of
/// an object is one without, and what is in it is itself its instance: a copy
/// at each would cost the depth of nested objects squared.
pub(super) fn binds_variables(c: &Checker, node: Node) -> bool {
    node.arity() > 1 && is_polymorphic(c, node)
}

#[cfg(test)]
mod tests {
    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<super::ConstrainedUse>(), 8);
    }
}
