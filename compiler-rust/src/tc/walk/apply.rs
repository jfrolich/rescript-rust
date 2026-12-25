//! Applications (CHECKER_REWRITE.md 10.22, "R5b-3 as designed").

use super::super::decl::{predefined_index, variable};
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, CONSTR, NONE, Node, Param, Ty, VAR};
use super::super::scope::{PASSES, RAISES, Resolved, ResolvedKind, WarningKind};
use super::super::{Declined, Stop};
use super::rows::{CallRow, DEFAULTED, OMITTED, WRAPPED};
use super::{CALLEE, ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ArgLabel, ExpressionDesc, PexpApply};
use crate::parser::longident::Longident;

const OPTION: u32 = predefined_index("option");

/// [`Matching::pending`]: the argument has its parameter.
const TAKEN: u32 = NONE - 1;

type Args<'a> = &'a [(ArgLabel, ExprIdx)];

/// Scratch of [`Walker::match_arguments`], used within one call of it.
#[derive(Default)]
pub struct Matching {
    /// By [`super::Name`]: the call that last had an argument of the label, and
    /// the first such argument without a parameter. Kept for the worker with
    /// `calls`, which only grows.
    labels: Vec<[u32; 2]>,
    calls: u32,
    /// By argument: the next one with its label, or [`TAKEN`].
    pending: Vec<u32>,
    /// The parameters a partial application leaves.
    omitted: Vec<Param>,
}

impl<'a> Walker<'a> {
    /// `Pexp_apply` (compiler/ml/typecore.ml:2808-2901).
    ///
    /// Slots: the callee's type; the type of the call, or [`NONE`] when it has
    /// too few arguments; the flags of its answer; then two for each argument, in the order of the
    /// parameters: its place in the call, with [`WRAPPED`], and the type of its
    /// parameter. A unification may link the arrow to an abbreviation of it, so
    /// its parts are kept and not the arrow. State 0 is the callee, state `i` the
    /// `i`th of those arguments.
    ///
    /// Cost: O(arguments); of the children's answers, [`Walker::commit_callee`]
    /// once, and at the end the lowering of the callee's type and one unification.
    pub(super) fn enter_apply(
        &mut self,
        node: ExprIdx,
        apply: PexpApply,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        if apply.transformed_jsx {
            return Err(Stop::Declined(Declined::Jsx));
        }
        self.push_frame(node, FrameKind::Apply, walk);
        // 2811: one more level, for a function that does not return.
        self.annot.c.g.begin_def();
        let callee = Walk {
            flags: CALLEE,
            ..walk.infer()
        };
        Ok(self.child(apply.funct, callee))
    }

    /// The callee or an argument is typed: the next argument, or the result.
    pub(super) fn resume_apply(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let open = self.w.frames[frame];
        let ExpressionDesc::Pexp_apply(apply) = &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("the frame of an application");
        };
        let args = arena.apply_args(apply.args);
        let base = open.base as usize;
        if open.state == 0 {
            // A partial application makes a function of what it is given
            // (`is_nonexpansive`, 2072-2077); a total one runs it.
            let flags = if apply.partial || self.passes(apply.funct, args) {
                child.flags
            } else {
                0
            };
            self.commit_callee(open.node, apply, args, child.ty, flags)?;
        } else {
            self.w.values[base + 2] &= child.flags;
        }
        let slot = base + 3 + 2 * open.state as usize;
        if let Some(&place) = self.w.values.get(slot) {
            self.w.frames[frame].state += 1;
            let mut expected = Ty(self.w.values[slot + 1]);
            let argument = args[(place & !WRAPPED) as usize].1;
            if place & WRAPPED != 0 {
                expected = self.option_part(argument, expected)?;
            }
            return Ok(self.child(argument, open.walk.expect(expected)));
        }
        let callee = Ty(self.w.values[base]);
        let result = Ty(self.w.values[base + 1]);
        let flags = self.w.values[base + 2] & NONEXPANSIVE;
        // 4629-4631: after the arguments' errors.
        if result.0 == NONE {
            return Err(self.wrong_count(apply.funct, args.len()));
        }
        self.pop_frame();
        self.annot.c.g.end_def();
        // `unify_var env (newvar ()) funct.exp_type` (2842): the variable is
        // new, so what remains is the lowering.
        self.lower(apply.funct, callee)?;
        self.result(open.node, open.walk, Typed { ty: result, flags }, NONE)
    }

    /// Whether a call of `function` with `args` is an external that evaluates its
    /// arguments and nothing else (`PASSES`, `RAISES`). O(1) a brace.
    fn passes(&self, mut function: ExprIdx, args: Args<'a>) -> bool {
        let arena = self.annot.arena;
        loop {
            match &arena.get_expanded_expr(function).pexp_desc {
                ExpressionDesc::Pexp_braces(braces) => function = braces.expr,
                ExpressionDesc::Pexp_ident(_) => break,
                _ => return false,
            }
        }
        let scopes = &*self.annot.scopes;
        let bits = match Resolved(self.w.rows.expr(function).resolved).kind() {
            ResolvedKind::Binder(binder) => scopes.binders.used[binder.0 as usize],
            ResolvedKind::Import(member) => {
                let (unit, value) = scopes.imported_value(member);
                let segment = &*scopes.units[unit as usize].segment;
                match segment.signature.values[value as usize].primitive {
                    NONE => 0,
                    row => {
                        let row = segment.signature.primitives[row as usize];
                        call_bits(segment.text(row.name))
                    }
                }
            }
            ResolvedKind::Unit(_) => return false,
        };
        bits & PASSES != 0
            || bits & RAISES != 0 && matches!(args, [(label, _)] if label.is_nolabel())
    }

    /// The type of the callee, committed to the call `node`
    /// (compiler/ml/typecore.ml:2826-2829, 4498-4540): a variable becomes an arrow of
    /// new variables with the labels of the arguments, with warning 20 for each
    /// argument when the function returns anything at all, so nothing; that of a
    /// partial application stays one. Then the slots of the frame are pushed. A
    /// type that is no arrow, and more arguments than parameters, are
    /// `Stop::Error` (`Apply_non_function`, `Uncurried_arity_mismatch`).
    ///
    /// Cost: `Checker::lower_args`, a head expansion, and
    /// [`Walker::match_arguments`]; for a variable `arguments + 2` nodes, one
    /// unification, and no step.
    fn commit_callee(
        &mut self,
        node: ExprIdx,
        apply: &PexpApply,
        args: Args<'a>,
        callee: Ty,
        flags: u32,
    ) -> Result<(), Stop> {
        // 2827-2829.
        self.annot.c.g.end_def();
        self.annot.c.lower_args(callee);
        self.annot.c.g.begin_def();
        self.w.values.extend([callee.0, NONE, flags]);
        let head = self
            .annot
            .c
            .expand_head(callee, ExpandMode::Safe)
            .map_err(|_clash| self.clash(apply.funct))?;
        let arrow = self.annot.c.g.nodes[head.0 as usize];
        match arrow.tag() {
            VAR if !apply.partial => self.commit_variable(apply.funct, args, head, arrow),
            ARROW if !apply.partial && args.len() as u32 > arrow.arity() => {
                // 4531: found before an argument is typed.
                Err(self.wrong_count(apply.funct, args.len()))
            }
            ARROW => self.match_arguments(node, apply, args, arrow),
            _ => Err(self.not_a_function(apply.funct)),
        }
    }

    /// The type `head` of a function, a variable, bound to the arrow of a call
    /// with `args` (4513-4528): each argument has its own parameter.
    fn commit_variable(
        &mut self,
        function: ExprIdx,
        args: Args<'a>,
        head: Ty,
        node: Node,
    ) -> Result<(), Stop> {
        let level = self.annot.c.g.level;
        if node.level >= level {
            for (_, argument) in args {
                let loc = self.annot.arena.get_expr(*argument).pexp_loc.0;
                self.warn(WarningKind::UnusedArgument, loc, 0);
            }
        }
        let slot = self.w.values.len() - 2;
        let first = self.annot.c.g.params.len() as u32;
        for (at, (label, _)) in args.iter().enumerate() {
            let ty = variable(&mut self.annot.c.g);
            let (label, loc) = self.annot.label(label);
            self.annot.c.g.params.push(Param { ty, label, loc });
            self.w.values.extend([at as u32, ty.0]);
        }
        let result = variable(&mut self.annot.c.g);
        self.w.values[slot] = result.0;
        let arrow = self.annot.c.g.push(Node {
            head: ARROW | (args.len() as u32) << 8,
            level,
            a: result.0,
            b: first,
        });
        self.unify_exp(function, head, arrow)
    }

    /// Each parameter of `arrow`, in order, with the first argument of its label
    /// that has none (compiler/ml/typecore.ml:4549-4650): the slots of the frame, and
    /// a [`CallRow`] when that is not every argument in its place.
    ///
    /// A parameter without an argument is `None` when it is optional and the
    /// call is total or has another argument without a label; else the call
    /// leaves it: an arrow of those is the type of a partial application, and a
    /// total one has too few arguments. An argument without a parameter is
    /// `Stop::Error` (`Apply_wrong_label`, `Apply_non_function`), but for the
    /// `()` of a call whose parameters are all `None`.
    ///
    /// OCaml looks for each parameter's argument from the first on
    /// (`extract_label`, compiler/ml/btype.ml:680). Here the arguments of a label
    /// are a list whose head is found by the label. Cost: 1 step an argument with
    /// a label, 1 a parameter, 1 an argument without a parameter.
    fn match_arguments(
        &mut self,
        node: ExprIdx,
        apply: &PexpApply,
        args: Args<'a>,
        arrow: Node,
    ) -> Result<(), Stop> {
        let total = !apply.partial;
        let call = self.arguments_by_label(args);
        let slot = self.w.values.len() - 2;
        let words = self.w.rows.call_args.len();
        self.w.matching.omitted.clear();
        let mut rest = args.len();
        // The first argument without a label that has no parameter.
        let mut plain = next_plain(args, 0);
        let mut in_place = true;
        let mut defaulted = 0;
        for at in 0..arrow.arity() {
            #[cfg(test)]
            super::super::steps::tick();
            let param = self.annot.c.g.params[(arrow.b + at) as usize];
            let optional = param.label != NONE && param.label & 1 != 0;
            let found = if param.label == NONE {
                let found = plain;
                if found != args.len() {
                    plain = next_plain(args, found + 1);
                }
                found
            } else {
                self.take_labelled(call, param.label).unwrap_or(args.len())
            };
            let place = if let Some((label, argument)) = args.get(found) {
                rest -= 1;
                self.w.matching.pending[found] = TAKEN;
                let given = matches!(label, ArgLabel::Optional(_));
                if given && !optional {
                    let loc = self.annot.arena.get_expr(*argument).pexp_loc.0;
                    self.warn(WarningKind::NonoptionalLabel, loc, param.label);
                }
                let wrapped = if optional && !given { WRAPPED } else { 0 };
                let place = found as u32 | wrapped;
                self.w.values.extend([place, param.ty.0]);
                place
            } else if optional && (total || plain != args.len()) {
                defaulted += 1;
                DEFAULTED
            } else {
                self.w.matching.omitted.push(param);
                if rest == 0 {
                    // Nothing after it: no place for it is kept (4602-4606).
                    continue;
                }
                OMITTED
            };
            in_place &= place & !WRAPPED == at;
            self.w.rows.call_args.extend([place, param.label]);
        }
        let entries = (self.w.rows.call_args.len() - words) / 2;
        let omitted = self.w.matching.omitted.len();
        if rest != 0 {
            // `f()` where every parameter is optional (4612-4619).
            let empty = total && rest == 1 && defaulted != 0 && defaulted == entries;
            if !(empty && plain != args.len() && self.is_unit(&args[plain])) {
                return Err(self.left_over(apply.funct, args, omitted + defaulted, Ty(arrow.a)));
            }
            in_place = false;
        }
        if in_place && entries == args.len() {
            self.w.rows.call_args.truncate(words);
        } else {
            self.w.rows.calls.push(CallRow {
                node,
                first: words as u32,
                len: entries as u32,
            });
        }
        if omitted == 0 {
            self.w.values[slot] = arrow.a;
        } else if !total {
            // 4634: at the level of the function's type.
            let g = &mut self.annot.c.g;
            let first = g.params.len() as u32;
            g.params.extend_from_slice(&self.w.matching.omitted);
            let rest = g.push(Node {
                head: ARROW | (omitted as u32) << 8,
                level: arrow.level,
                a: arrow.a,
                b: first,
            });
            self.w.values[slot] = rest.0;
        }
        Ok(())
    }

    /// The list of the arguments of each label, for
    /// [`Walker::take_labelled`]; the number of the call. 1 step an argument with a
    /// label.
    fn arguments_by_label(&mut self, args: Args<'a>) -> u32 {
        self.w.matching.pending.clear();
        self.w.matching.pending.resize(args.len(), NONE);
        if self.w.matching.calls == u32::MAX {
            self.w.matching.labels.fill([0; 2]);
            self.w.matching.calls = 0;
        }
        self.w.matching.calls += 1;
        let call = self.w.matching.calls;
        for (at, (label, _)) in args.iter().enumerate().rev() {
            if label.is_nolabel() {
                continue;
            }
            #[cfg(test)]
            super::super::steps::tick();
            let name = (self.annot.label(label).0 >> 1) as usize;
            let Matching { labels, pending, .. } = &mut self.w.matching;
            if name >= labels.len() {
                labels.resize(name + 1, [0; 2]);
            }
            let first = &mut labels[name];
            if first[0] == call {
                pending[at] = first[1];
            }
            *first = [call, at as u32];
        }
        call
    }

    /// The first argument of `call` with the name of `label` that has no
    /// parameter, which has one now. O(1).
    fn take_labelled(&mut self, call: u32, label: u32) -> Option<usize> {
        let Matching { labels, pending, .. } = &mut self.w.matching;
        let first = labels.get_mut((label >> 1) as usize)?;
        if first[0] != call || first[1] == NONE {
            return None;
        }
        let at = first[1] as usize;
        first[1] = pending[at];
        Some(at)
    }

    /// The error of a call with an argument that has no parameter (4620-4641):
    /// `Apply_wrong_label` at the first one, or `Apply_non_function` when all
    /// parameters have an argument and the result is no function. 1 step an
    /// argument.
    #[cold]
    fn left_over(&mut self, function: ExprIdx, args: Args<'a>, without: usize, result: Ty) -> Stop {
        if without == 0 {
            let head = self.annot.c.expand_head(result, ExpandMode::Safe);
            let head = head.unwrap_or(result);
            if self.annot.c.g.nodes[head.0 as usize].tag() != ARROW {
                return self.not_a_function(function);
            }
        }
        let first = self.w.matching.pending.iter().position(|&next| next != TAKEN);
        let (label, argument) = &args[first.expect("an argument is left")];
        let label = self.annot.label(label).0;
        let loc = self.annot.arena.get_expr(*argument).pexp_loc.0;
        self.refuse(ErrorKind::ApplyWrongLabel, loc, label)
    }

    /// `extract_option_type` (compiler/ml/typecore.ml:418-421): what the type of an
    /// optional parameter is an `option` of, for an argument that is not given
    /// with `?`. A parameter has another type only when a call `f(~a=?x)` of an
    /// unknown function made it and nothing has said more: OCaml stops with an
    /// assertion there, and here it is a clash at the argument. A head expansion.
    fn option_part(&mut self, argument: ExprIdx, ty: Ty) -> Result<Ty, Stop> {
        let head = self.annot.c.expand_head(ty, ExpandMode::Safe);
        let head = self.annot.c.g.nodes[head.unwrap_or(ty).0 as usize];
        if head.tag() == CONSTR && head.a == OPTION {
            return Ok(self.annot.c.g.lists[head.b as usize + 1]);
        }
        Err(self.clash(argument))
    }

    /// Whether an argument is `()` as written, without a label. O(1).
    fn is_unit(&self, (label, argument): &(ArgLabel, ExprIdx)) -> bool {
        let arena = self.annot.arena;
        label.is_nolabel()
            && match &arena.get_expanded_expr(*argument).pexp_desc {
                ExpressionDesc::Pexp_construct(lid, parts) => {
                    matches!(arena.get_longident(lid.txt), Longident::Lident(name) if arena.get_string(*name) == "()")
                        && arena.expr_list(parts.txt).is_empty()
                }
                _ => false,
            }
    }

    /// `Apply_non_function` at the function of a call. O(1).
    #[cold]
    fn not_a_function(&mut self, function: ExprIdx) -> Stop {
        let loc = self.location(function);
        self.refuse(ErrorKind::ApplyNonFunction, loc, NONE)
    }

    /// `Uncurried_arity_mismatch` at the function of a call with `count`
    /// arguments. O(1).
    #[cold]
    fn wrong_count(&mut self, function: ExprIdx, count: usize) -> Stop {
        let loc = self.location(function);
        self.refuse(ErrorKind::UncurriedArityMismatch, loc, count as u32)
    }
}

/// The bits of `Binders::used` that say what a call of the external `primitive`
/// does. O(1).
pub(super) fn call_bits(primitive: &str) -> u8 {
    match primitive {
        "%component_identity" => PASSES,
        "%raise" => RAISES,
        _ => 0,
    }
}

/// The first argument without a label from place `from` on, or their number.
/// Of all calls for one application, O(arguments).
fn next_plain(args: Args<'_>, from: usize) -> usize {
    let plain = args[from..].iter().position(|(label, _)| label.is_nolabel());
    plain.map_or(args.len(), |at| from + at)
}
