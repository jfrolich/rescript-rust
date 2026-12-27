//! The error of a refused group whose recursion is not regular
//! (`check_recursion`, compiler/ml/typedecl.ml:1006-1069). (R5a-8)
//!
//! `Decls::same_parameters` and step 18 decide whether a group is refused.
//! OCaml finds what they refuse on one walk over the expansions, before step
//! 18, and that walk decides which error the user reads. It costs a copy of
//! the manifest for every use it expands, so it is made here for a group that
//! is refused already, and never for an accepted one.

use super::decl::{DeclError, DeclErrorKind, Decls, expansion_flag, own_type};
use super::decl_constraints::binds_variables;
use super::expand::PRIVATE;
use super::graph::{CONSTR, NONE, Node, Ty, VAR};
use super::walk::typetexp::Annot;
use crate::parser::ast::TypeDeclaration;

/// The steps of one group's walk. OCaml has no bound: it expands every use of
/// a type that no expansion around it is of, which n types that use each
/// other twice make 2 to the n. A group that needs more gets the error of the
/// check that refused it.
const LIMIT: u32 = 1 << 16;

/// Which expansion a type was met in: the type that was expanded (`cpath`),
/// and the expansion around that one (the rest of `prev_exp`).
#[derive(Clone, Copy)]
#[repr(C)]
struct Expansion {
    of: u32,
    around: u32,
}

impl Decls {
    /// The error of a group that a check has refused, in [`Decls::error`]:
    /// `Parameters_differ` or the `Constraint_failed` of `check_recursion`
    /// (1020-1046) at the declaration it is found in. Without one, the error
    /// is that of the check.
    ///
    /// Cost: at most [`LIMIT`] steps for the group, a step a type met, a node
    /// copied and an expansion around a use; and not counted in it, a
    /// unification for each parameter of an expansion and a `Checker::equal`
    /// for each use of the declaration walked. Only for a unit that is
    /// dropped.
    #[cold]
    pub(super) fn irregular(&mut self, annot: &mut Annot<'_>, group: &[TypeDeclaration]) {
        // What `Decls::stop_expansions` took from a use that is no instance:
        // here such a use is an error.
        for type_index in self.group..self.group + self.group_len {
            let row = self.rows[type_index as usize];
            let info = &mut annot.c.types.rows[type_index as usize];
            if info.manifest != NONE {
                info.flags |= expansion_flag(row.kind, row.flags);
            }
        }
        let mut fuel = LIMIT;
        for (at, declaration) in group.iter().enumerate() {
            let found = self.irregular_use(annot, self.group + at as u32, &mut fuel);
            if let Some((kind, definition, left, right)) = found {
                self.error = Some(DeclError {
                    kind,
                    loc: declaration.ptype_loc.0,
                    left,
                    right,
                    definition,
                });
                return;
            }
        }
    }

    /// `check_recursion` of one declaration: the first use on the walk that
    /// is an error, as its kind, the type whose definition it is in and the
    /// two types.
    fn irregular_use(
        &mut self,
        annot: &mut Annot<'_>,
        type_index: u32,
        fuel: &mut u32,
    ) -> Option<(DeclErrorKind, u32, Ty, Ty)> {
        if annot.c.types.info(type_index).arity == 0
            || self.rows[type_index as usize].manifest.0 == NONE
        {
            return None;
        }
        let met = self.marks(1);
        let (own, body) = self.expansion(annot, type_index, true);
        let mut expansions = vec![Expansion {
            of: type_index,
            around: NONE,
        }];
        let mut work = vec![(body, 0)];
        while let Some((ty, within)) = work.pop() {
            spend(fuel, 1)?;
            let ty = annot.c.g.repr(ty);
            if std::mem::replace(self.mark(annot.c, ty), met) == met {
                continue;
            }
            let node = annot.c.g.nodes[ty.0 as usize];
            if binds_variables(annot.c, node) {
                let body = annot.c.instance_poly(false, false, ty, &mut Vec::new());
                work.push((body, within));
                continue;
            }
            let first = work.len();
            let mut at = 0;
            while let Some(child) = annot.c.child(node, at) {
                work.push((child, within));
                at += 1;
            }
            work[first..].reverse();
            if node.tag() != CONSTR {
                continue;
            }
            let used = node.a;
            if used == type_index {
                let arguments = arguments(annot, node);
                if !annot.c.equal(false, &own, &arguments) {
                    let regular = own_type(&mut annot.c.g, type_index, &own);
                    let definition = expansions[within as usize].of;
                    return Some((DeclErrorKind::ParametersDiffer, definition, ty, regular));
                }
            } else if self.is_expanded(annot, used) && !is_within(&expansions, within, used, fuel)? {
                let arguments = arguments(annot, node);
                let made = annot.c.g.nodes.len();
                let (params, body) = self.expansion(annot, used, false);
                spend(fuel, annot.c.g.nodes.len() - made)?;
                for (&param, &argument) in params.iter().zip(&arguments) {
                    if annot.c.unify(param, argument).is_err() {
                        // `params0`, not an instance: the names stay.
                        let row = self.rows[used as usize];
                        let params =
                            &self.params[row.params as usize..][..usize::from(row.arity)];
                        let declared = own_type(&mut annot.c.g, used, params);
                        return Some((DeclErrorKind::ConstraintFailed, NONE, ty, declared));
                    }
                }
                // Before the arguments, as in OCaml.
                work.push((body, expansions.len() as u32));
                expansions.push(Expansion {
                    of: used,
                    around: within,
                });
            }
        }
        None
    }

    /// O(1): `find_type_expansion` has one for this type of the group
    /// (compiler/ml/env.ml): it is an abbreviation, and not a private one.
    fn is_expanded(&self, annot: &Annot<'_>, type_index: u32) -> bool {
        (self.group..self.group + self.group_len).contains(&type_index)
            && self.rows[type_index as usize].manifest.0 != NONE
            && annot.c.types.info(type_index).flags & PRIVATE == 0
    }

    /// `instance_parameterized_type ?keep_names`: new parameters and the
    /// manifest over them, in one copy session. The cost of the copy.
    fn expansion(
        &self,
        annot: &mut Annot<'_>,
        type_index: u32,
        keep_names: bool,
    ) -> (Vec<Ty>, Ty) {
        let row = self.rows[type_index as usize];
        let params = &self.params[row.params as usize..][..usize::from(row.arity)];
        let g = &mut annot.c.g;
        let first = g.nodes.len();
        g.copy_begin();
        let params = params.iter().map(|&param| g.copy_ref(param)).collect();
        let body = g.copy_ref(row.manifest);
        g.copy_drain();
        if keep_names {
            // Node `first + i` is the copy of `work[i]` (`Graph::copy_begin`).
            for at in 0..g.work.len() {
                let source = g.nodes[g.work[at].0 as usize];
                if source.tag() == VAR {
                    g.nodes[first + at].a = source.a;
                }
            }
        }
        annot.copied(first);
        (params, body)
    }
}

/// The arguments of a use. O(arity).
fn arguments(annot: &Annot<'_>, node: Node) -> Vec<Ty> {
    annot.c.g.lists[node.b as usize + 1..][..node.arity() as usize].to_vec()
}

/// `count` steps of the walk, `None` when it has no more. O(1).
fn spend(fuel: &mut u32, count: usize) -> Option<()> {
    #[cfg(test)]
    super::steps::tick();
    *fuel = fuel.checked_sub(u32::try_from(count).ok()?)?;
    Some(())
}

/// `List.mem path' prev_exp`, `None` when the walk has no more steps. 1 step
/// an expansion around this one, of which there is one a type of the group at
/// most.
fn is_within(
    expansions: &[Expansion],
    mut within: u32,
    used: u32,
    fuel: &mut u32,
) -> Option<bool> {
    while within != NONE {
        spend(fuel, 1)?;
        let expansion = expansions[within as usize];
        if expansion.of == used {
            return Some(true);
        }
        within = expansion.around;
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<super::Expansion>(), 8);
    }
}
