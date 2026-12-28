//! Applications (CHECKER_REWRITE.md 10.22, "R5b-3 as designed").

use super::super::decl::{RECORD, predefined_index, variable};
use super::super::expand::ExpandMode;
use super::super::graph::{ARROW, CONSTR, NONE, Node, Param, Ty, VAR};
use super::super::scope::WarningKind;
use super::super::{Declined, Stop};
use super::rows::{CallRow, DEFAULTED, OMITTED, WRAPPED};
use super::{
    CALLEE, ErrorKind, Flow, FrameKind, Ignored, JSX_COMPONENT, NONEXPANSIVE, Typed, Walk, Walker,
    rules,
};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ArgLabel, ExpressionDesc, PexpApply};
use crate::parser::longident::Longident;

const OPTION: u32 = predefined_index("option");

/// [`Matching::pending`]: the argument has its parameter.
const TAKEN: u32 = NONE - 1;

type Args<'a> = &'a [(ArgLabel, ExprIdx)];

/// Scratch of [`Walker::match_arguments`], used within one call of it, and
/// `labels` of an object literal while its names are read.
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

impl Matching {
    /// The number of a new call: no label has an argument in it. O(1); once in
    /// 2^32 calls O(names).
    pub(super) fn begin(&mut self) -> u32 {
        if self.calls == u32::MAX {
            self.labels.fill([0; 2]);
            self.calls = 0;
        }
        self.calls += 1;
        self.calls
    }

    /// The place `name` had in `call`, if any; its place is `at` from now on.
    /// Amortized O(1).
    pub(super) fn place(&mut self, call: u32, name: usize, at: u32) -> Option<u32> {
        if name >= self.labels.len() {
            self.labels.resize(name + 1, [0; 2]);
        }
        let [of, before] = std::mem::replace(&mut self.labels[name], [call, at]);
        (of == call).then_some(before)
    }
}

impl<'a> Walker<'a> {
    /// `Pexp_apply` (compiler/ml/typecore.ml:2808-2901).
    ///
    /// Slots: the callee's type; the type of the call, or [`NONE`] when it has
    /// too few arguments; the flags of its answer, with the rule of the callee when
    /// the call goes by one; then two for each argument, in the order of the
    /// parameters: its place in the call, with [`WRAPPED`], and the type of its
    /// parameter. A unification may link the arrow to an abbreviation of it, so
    /// its parts are kept and not the arrow. State 0 is the callee, state `i` the
    /// `i`th of those arguments.
    ///
    /// Cost: O(arguments); of the children's answers, [`Walker::commit_callee`]
    /// once, for one function [`Walker::expect_promise`], and at the end the lowering
    /// of the callee's type and one unification.
    pub(super) fn enter_apply(
        &mut self,
        node: ExprIdx,
        apply: PexpApply,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Apply, walk);
        // 2811: one more level, for a function that does not return.
        self.annot.c.g.begin_def();
        Ok(self.child(apply.funct, walk.infer().with(CALLEE)))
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
            let rule = rules::of(child.flags);
            let rule = if rules::applies(rule, args) { rule } else { 0 };
            if rules::is_operator(rule) {
                return Ok(self.enter_operator(frame, child.ty, rule));
            }
            if rule == rules::UNSAFE_ASYNC {
                self.expect_promise(open.node, child.ty, open.walk)?;
            }
            // A partial application makes a function of what it is given
            // (`is_nonexpansive`, 2072-2077); a total one runs it, but for the two
            // whose rule this is.
            let flags = match rule {
                rules::RAISE | rules::COMPONENT_IDENTITY => NONEXPANSIVE,
                _ if apply.partial => child.flags & NONEXPANSIVE,
                _ => 0,
            };
            let rows = self.w.rows.calls.len();
            self.commit_callee(open.node, apply, args, child.ty, flags | rules::flags(rule))?;
            let row = self.w.rows.calls.get(rows).copied();
            if let Some(row) = row {
                self.arguments_moved(base, rule, apply, row)?;
            } else if apply.partial && !self.w.matching.omitted.is_empty() {
                // `is_ignore` (2493) asks for one parameter.
                self.w.values[base + 2] &= NONEXPANSIVE;
            }
        } else {
            let flags = self.w.values[base + 2];
            if rules::of(flags) == rules::IGNORE {
                self.ignored(args[0].1, child.ty, apply.partial);
            }
            if self.node_of(child.ty).tag() == ARROW {
                let last = base + 3 + 2 * (open.state as usize - 1);
                let (place, mut expected) = (self.w.values[last], Ty(self.w.values[last + 1]));
                let argument = args[(place & !WRAPPED) as usize].1;
                if place & WRAPPED != 0 {
                    expected = self.option_part(argument, expected)?;
                }
                self.leave_argument(argument, child.ty, expected)?;
            }
            self.w.values[base + 2] = flags & (child.flags | !NONEXPANSIVE);
        }
        let slot = base + 3 + 2 * open.state as usize;
        if let Some(&place) = self.w.values.get(slot) {
            self.w.frames[frame].state += 1;
            let mut expected = Ty(self.w.values[slot + 1]);
            let argument = args[(place & !WRAPPED) as usize].1;
            if place & WRAPPED != 0 {
                expected = self.option_part(argument, expected)?;
            }
            let mut walk = open.walk.expect(expected);
            if apply.transformed_jsx && open.state == 0 && place & WRAPPED == 0 {
                walk = walk.with(JSX_COMPONENT);
            }
            return Ok(self.child(argument, walk));
        }
        let callee = Ty(self.w.values[base]);
        let result = Ty(self.w.values[base + 1]);
        let flags = self.w.values[base + 2] & NONEXPANSIVE;
        // 4629-4631: after the arguments' errors.
        if result.0 == NONE {
            return Err(self.wrong_count(apply.funct, args.len()));
        }
        // The second argument, when it is one and has no label.
        let props = match args.get(1) {
            Some((ArgLabel::Nolabel, _)) if apply.transformed_jsx => Ty(self.w.values[base + 6]),
            _ => Ty(NONE),
        };
        self.pop_frame();
        self.annot.c.g.end_def();
        if props.0 != NONE {
            self.check_jsx_props(open.node, props)?;
        }
        // `unify_var env (newvar ()) funct.exp_type` (2842): the variable is
        // new, so what remains is the lowering.
        self.lower(apply.funct, callee)?;
        self.result(open.node, open.walk, Typed { ty: result, flags }, NONE)
    }

    /// The call of `Primitive_promise.unsafe_async` at `node`: its result has the
    /// type that is expected before its argument is typed
    /// (compiler/ml/typecore.ml:2816-2826). A head expansion and one unification.
    fn expect_promise(&mut self, node: ExprIdx, callee: Ty, walk: Walk) -> Result<(), Stop> {
        if walk.expected.0 == NONE {
            return Ok(());
        }
        let head = self.annot.c.expand_head(callee, ExpandMode::Safe);
        let head = self.annot.c.g.nodes[head.unwrap_or(callee).0 as usize];
        if head.tag() != ARROW {
            return Ok(());
        }
        let expected = self.instance_of(walk.expected);
        self.unify_exp(node, Ty(head.a), expected)
    }

    /// A call with a [`CallRow`]. `throw` with a
    /// parameter besides the exception is no `throw` to `is_nonexpansive`
    /// (compiler/ml/typecore.ml:2119-2129), nor such an `ignore` one to `is_ignore`
    /// (2493). The rules of JSX are about the first two parameters: a function of a
    /// JSX module that has others before them declines. O(1).
    #[cold]
    fn arguments_moved(
        &mut self,
        base: usize,
        rule: u8,
        apply: &PexpApply,
        row: CallRow,
    ) -> Result<(), Stop> {
        if matches!(rule, rules::RAISE | rules::IGNORE) {
            self.w.values[base + 2] = 0;
        }
        let words = &self.w.rows.call_args[row.first as usize..][..2 * row.len as usize];
        let places = words.chunks(2).map(|entry| entry[0] & !WRAPPED);
        if apply.transformed_jsx && !places.take(2).eq([0, 1]) {
            return Err(Stop::Declined(Declined::Jsx));
        }
        Ok(())
    }

    /// The argument of `ignore` is typed (compiler/ml/typecore.ml:4499-4506): a
    /// function gives warning 5 in a partial application, and a variable is looked
    /// at again at the end of the unit ([`Walker::check_ignored`]). A head
    /// expansion.
    fn ignored(&mut self, argument: ExprIdx, ty: Ty, partial: bool) {
        let head = self.annot.c.expand_head(ty, ExpandMode::Safe);
        let loc = self.typed_location(argument);
        match self.annot.c.g.nodes[head.unwrap_or(ty).0 as usize].tag() {
            ARROW if partial => self.warn(WarningKind::PartialApplication, loc, 0),
            VAR => {
                let row = self.w.ignored.len() as u32;
                self.w.ignored.push(Ignored { ty, loc });
                self.annot.scopes.arm_ignored(row);
            }
            _ => {}
        }
    }

    /// `check_application_result` (compiler/ml/typecore.ml:2277-2282) of row `row` of
    /// `WalkState::ignored`, at the end of the unit: warning 5 when it is a
    /// function now. A head expansion.
    pub fn check_ignored(&mut self, row: u32) {
        let Ignored { ty, loc } = self.w.ignored[row as usize];
        let head = self.annot.c.expand_head(ty, ExpandMode::Safe);
        if self.annot.c.g.nodes[head.unwrap_or(ty).0 as usize].tag() == ARROW {
            self.warn(WarningKind::PartialApplication, loc, 0);
        }
    }

    /// `check_jsx_props` (compiler/ml/typecore.ml:2523-2532): the props of the JSX
    /// element `node` are not an unboxed record, which is the value of its
    /// field. [`Walker::concrete`].
    fn check_jsx_props(&mut self, node: ExprIdx, props: Ty) -> Result<(), Stop> {
        if let Some(concrete) = self.concrete(props) {
            let run = self.members_of(concrete.declaration);
            if run.kind == RECORD && run.unboxed {
                let loc = self.location(node);
                return Err(self.refuse(ErrorKind::JsxUnboxedProps, loc, NONE));
            }
        }
        Ok(())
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
                let loc = self.location(*argument);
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
    /// a [`CallRow`] when that is not every argument as written in its place.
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
                    let loc = self.location(*argument);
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
            in_place &= place == at;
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
        let call = self.w.matching.begin();
        for (at, (label, _)) in args.iter().enumerate().rev() {
            if label.is_nolabel() {
                continue;
            }
            #[cfg(test)]
            super::super::steps::tick();
            let name = (self.annot.label(label).0 >> 1) as usize;
            if let Some(next) = self.w.matching.place(call, name, at as u32) {
                self.w.matching.pending[at] = next;
            }
        }
        call
    }

    /// The first argument of `call` with the name of `label` that has no
    /// parameter, which has one now. O(1).
    fn take_labelled(&mut self, call: u32, label: u32) -> Option<usize> {
        let Matching {
            labels, pending, ..
        } = &mut self.w.matching;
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
        let first = self
            .w
            .matching
            .pending
            .iter()
            .position(|&next| next != TAKEN);
        let (label, argument) = &args[first.expect("an argument is left")];
        let label = self.annot.label(label).0;
        let loc = self.location(*argument);
        self.refuse(ErrorKind::ApplyWrongLabel, loc, label)
    }

    /// `extract_option_type` (compiler/ml/typecore.ml:418-421): what the type of an
    /// optional parameter is an `option` of, for an argument that is not given
    /// with `?`. A parameter has another type only when a call `f(~a=?x)` of an
    /// unknown function made it and nothing has said more: OCaml stops with an
    /// assertion there, and here it is a clash at the argument. A head expansion.
    pub(super) fn option_part(&mut self, argument: ExprIdx, ty: Ty) -> Result<Ty, Stop> {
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
        let loc = self.typed_location(function);
        self.refuse(ErrorKind::ApplyNonFunction, loc, NONE)
    }

    /// `Uncurried_arity_mismatch` at the function of a call with `count`
    /// arguments. O(1).
    #[cold]
    fn wrong_count(&mut self, function: ExprIdx, count: usize) -> Stop {
        let loc = self.typed_location(function);
        self.refuse(ErrorKind::UncurriedArityMismatch, loc, count as u32)
    }
}

/// The first argument without a label from place `from` on, or their number.
/// Of all calls for one application, O(arguments).
fn next_plain(args: Args<'_>, from: usize) -> usize {
    let plain = args[from..]
        .iter()
        .position(|(label, _)| label.is_nolabel());
    plain.map_or(args.len(), |at| from + at)
}
