//! Step 18 of a group of type declarations (CHECKER_REWRITE 10.3, 10.19):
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

use super::Stop;
use super::decl::{DeclErrorKind, Decls};
use super::expand::{ExpandMode, PLAIN_PARAMS};
use super::graph::{ARROW, CONSTR, NONE, Node, Ty, VAR};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::unify::Checker;
use super::walk::typetexp::Annot;
use crate::parse_arena::CoreTypeIdx;
use crate::parser::ast::{ConstructorArguments, TypeDeclaration, TypeKind};

/// A use of a constructor without `expand::PLAIN_PARAMS`, and the location
/// of the member or manifest it is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ConstrainedUse {
    pub ty: Ty,
    pub loc: u32,
}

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
}

impl Constraints {
    /// Every table as text.
    #[cfg(test)]
    pub(super) fn contents(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?}",
            self.uses, self.work, self.pairs, self.bound, self.univars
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
        } = self;
        uses.clear();
        work.clear();
        pairs.clear();
        bound.clear();
        univars.clear();
    }
}

impl Decls {
    /// `check_constraints` of each declaration of the group in order
    /// (compiler/ml/typedecl.ml:833-893, called at 1654): its members, then
    /// its manifest. `Stop::Error` with [`DeclErrorKind::ConstraintFailed`]:
    /// the first use OCaml finds, and a new instance of its declaration.
    ///
    /// Cost: one load for a unit without a constrained declaration. Else 1
    /// step a node of each declaration's types, and [`Decls::matches_params`]
    /// a use of a constrained constructor.
    pub(super) fn check_constraints(
        &mut self,
        annot: &mut Annot<'_>,
        group: &[TypeDeclaration],
    ) -> Result<(), Stop> {
        if annot.st.params.is_empty() {
            return Ok(());
        }
        // `backtrack` of each `matches` (compiler/ml/ctype.ml:3174): an
        // expansion of a declaration of the group unifies.
        let token = annot.c.g.speculate();
        let failed = self.constraints_of_group(annot, group);
        annot.c.restore(token);
        annot.c.cleanup_abbrev();
        match failed {
            Some(ConstrainedUse { ty, loc }) => {
                let kind = DeclErrorKind::ConstraintFailed;
                let declared = declared_instance(annot, ty);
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
            self.uses_of_constrained(annot, self.group + at as u32, declaration);
            // The last first: what a use below another expands to is then
            // known when the other is matched. The first that fails is
            // OCaml's.
            let mut failed = None;
            for at in (0..self.constraints.uses.len()).rev() {
                let used = self.constraints.uses[at];
                if !self.matches_params(annot, used.ty) {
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
        let mut at = self.types_of(row).start;
        let mut member = |decls: &mut Decls, annot: &mut Annot<'_>, written: CoreTypeIdx| {
            let ty = decls.types[at];
            at += 1;
            decls.uses_in(annot, ty, written, met);
        };
        match &declaration.ptype_kind {
            TypeKind::Ptype_record(labels) => {
                for label in labels {
                    member(self, annot, label.pld_type);
                }
            }
            TypeKind::Ptype_variant(constructors) => {
                for constructor in constructors {
                    if let ConstructorArguments::Pcstr_tuple(arguments) = &constructor.pcd_args {
                        for &argument in arguments {
                            member(self, annot, argument);
                        }
                    }
                }
            }
            TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
        }
        if let Some(written) = declaration.ptype_manifest {
            self.uses_in(annot, row.manifest, written, met);
        }
    }

    /// `check_constraints_rec` (806-826) without its test: the uses below
    /// `root` that no walk with the mark `met` has met, parents before
    /// children and those in order. 1 step a node.
    fn uses_in(&mut self, annot: &mut Annot<'_>, root: Ty, written: CoreTypeIdx, met: u32) {
        let loc = annot.arena.get_core_type(written).ptyp_loc.0;
        self.constraints.work.push(root);
        while let Some(ty) = self.constraints.work.pop() {
            #[cfg(test)]
            super::steps::tick();
            let ty = annot.c.g.repr(ty);
            if std::mem::replace(self.mark(annot.c, ty), met) == met {
                continue;
            }
            let node = annot.c.g.nodes[ty.0 as usize];
            if is_polymorphic(annot.c, node) {
                let univars = &mut self.constraints.univars;
                univars.clear();
                let body = annot.c.instance_poly(false, false, ty, univars);
                self.constraints.work.push(body);
                continue;
            }
            if node.tag() == CONSTR && annot.c.types.info(node.a).reserved & PLAIN_PARAMS == 0 {
                self.constraints.uses.push(ConstrainedUse { ty, loc });
            }
            let first = self.constraints.work.len();
            let mut at = 0;
            while let Some(child) = annot.c.child(node, at) {
                self.constraints.work.push(child);
                at += 1;
            }
            self.constraints.work[first..].reverse();
        }
    }

    /// `Ctype.matches env ty ty'` (compiler/ml/ctype.ml:3163-3175) for a use
    /// `ty` and an instance `ty'` of its declaration: whether its arguments
    /// are the declared parameters with a type for each variable. The
    /// arguments in order and the types below them in order, as `unify` goes
    /// (3135-3141 of `rigidify`: the variables of `ty` stay what they are, so
    /// only those of the declaration can stand for something).
    ///
    /// Cost: 1 step a node of the parameters, with its expansion and the
    /// argument's; and `Checker::equal` for a node of them that is met again.
    fn matches_params(&mut self, annot: &mut Annot<'_>, ty: Ty) -> bool {
        let node = annot.c.g.nodes[ty.0 as usize];
        let first = annot.st.params_of[node.a as usize];
        self.constraints.bound.clear();
        self.constraints.pairs.clear();
        for at in (0..node.arity()).rev() {
            #[cfg(test)]
            super::steps::tick();
            let argument = annot.c.g.lists[(node.b + 1 + at) as usize];
            let param = annot.st.params[(first + at) as usize];
            self.constraints.pairs.push([argument, param]);
        }
        // The marks are consecutive: the node of `bound[i]` has `base + i`.
        let base = self.marks(1);
        self.constraints.bound.push(ty);
        while let Some([argument, param]) = self.constraints.pairs.pop() {
            #[cfg(test)]
            super::steps::tick();
            let param = annot.c.g.repr(param);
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
            if annot.c.g.nodes[param.0 as usize].tag() == VAR {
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
/// a parameter of an arrow. The nodes of a constraint are those an annotation
/// makes, which are no others yet: a row or a package declines.
fn same_head(c: &Checker, left: Node, right: Node) -> bool {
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
fn declared_instance(annot: &mut Annot<'_>, ty: Ty) -> Ty {
    let type_index = annot.c.g.nodes[ty.0 as usize].a;
    let mark = annot.st.values.len();
    let arity = annot.instance_params(type_index);
    let b = annot.c.g.lists.len() as u32;
    annot.c.g.lists.push(Ty(NONE));
    let params = &annot.st.values[mark..];
    annot.c.g.lists.extend_from_slice(params);
    annot.st.values.truncate(mark);
    let level = annot.c.g.level;
    annot.c.g.push(Node {
        head: CONSTR | arity << 8,
        level,
        a: type_index,
        b,
    })
}

/// O(1): the node is a polymorphic type (`Tpoly`).
fn is_polymorphic(c: &Checker, node: Node) -> bool {
    node.head & EXTENDED != 0 && c.extras.descriptors[node.a as usize] == ExtraDescriptor::Poly
}

#[cfg(test)]
mod tests {
    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<super::ConstrainedUse>(), 8);
    }
}
