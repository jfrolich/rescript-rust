//! Continuations for the level-L to level-J lowering (BACKEND_LOWERING §1).
//! Context references are indices, never references into growing state pools.
mod args;
mod assign;
mod loops;
mod label;
mod try_;
mod ffi_args;
mod external;
mod call;
mod cond;
mod exit;
mod export;
mod globals;
pub mod js;
pub(crate) mod js_oxc;
pub(crate) mod js_oxc_file;
mod js_oxc_stmt;
pub mod js_stmt;
pub(crate) mod names;
pub(crate) mod seal;
pub(crate) mod shake;
pub(crate) mod splice;
pub(crate) mod walk;
mod expr;
mod konst;
mod prim;
mod record;
mod rec;
pub(crate) mod project;
pub(crate) mod rest;
mod tail;
mod import;
mod jsx;
mod prim_cmp;
mod prim_block;
mod switch;
mod variant;
mod untagged;
mod location;
#[cfg(test)]
mod oracle_tests;
pub mod out;
mod unit;
pub(crate) mod scope;

use super::bridge::Unsupported;
use super::{Bir, NodeId, VarId, View};
use crate::ident::Ident;
use crate::bir::l::norm::InReturn;
use crate::emit::row;
use crate::lambda::lam_compat::LetKind;
pub use out::{Finished, Free, FreeId, FreePool, Out, Probed, Span, StatementStack};

/// K7: C:3989 compile_recursive_function_expr, function-local return record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopRef(pub u32);
/// K12: C:6092 with_static_jump_handler, the number of visible jump labels.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct JumpTop(pub u32);
/// K11: C:2044 push_loop, visible loop-frame height.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoopTop(pub u32);

/// K1–K7: the continuation, independent of the traversal machinery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cont {
    /// Evaluate for effects, optionally returning.
    Effect(Tail),
    /// Produce a value, optionally recognizing tail calls.
    Value(Tail),
    /// Bind the result with its declaration kind.
    Declare(LetKind, VarId),
    /// Assign the result to an existing variable.
    Assign(VarId),
}
/// K1/K6: C:1529 compile_expr and C:3067 compile_return_output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tail {
    /// Not in tail position.
    No,
    /// Tail position with return policy.
    Return(Ret),
}
/// K7/K8/K14: C:3543 with_try_body_context and C:3091 compile_staticcatch_in_return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ret {
    /// Tail position protected by an exception handler.
    InTry,
    /// Ordinary function return and optional self-call loop.
    Named {
        /// Enclosing function loop record, if any.
        loop_: Option<LoopRef>,
        /// Whether a static catch encloses this return.
        in_catch: bool,
    },
}
/// K1–K14: context passed by value, including function and control boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cx {
    /// Requested output continuation.
    pub cont: Cont,
    /// Number of visible jump labels.
    pub jumps: JumpTop,
    /// Switches since the nearest loop.
    pub switch_depth: u32,
    /// Visible loop-frame height.
    pub loops: LoopTop,
    /// A conditional reads whether this output is free (1.5): a leaf stays
    /// deferred, also in the direct mode of invariant P1.
    pub probing: bool,
}
impl Cx {
    /// K10: C:1997 with_function_scope; no control state crosses a function.
    /// Cost: O(1), five fields written.
    pub fn new(cont: Cont) -> Self {
        Self {
            cont,
            jumps: JumpTop(0),
            switch_depth: 0,
            loops: LoopTop(0),
            probing: false,
        }
    }
    /// K1: C:1529 compile_expr (V).
    pub fn value() -> Self {
        Self::new(Cont::Value(Tail::No))
    }
    /// K2: C:4603 compile_effect_output (E, value retained).
    pub fn effect() -> Self {
        Self::new(Cont::Effect(Tail::No))
    }
    /// K4: C:2411 compile_let_binding_output (D).
    pub fn declare(kind: LetKind, var: VarId) -> Self {
        Self::new(Cont::Declare(kind, var))
    }
    /// K5: C:5331 compile_assign_to_target_output (A).
    pub fn assign(var: VarId) -> Self {
        Self::new(Cont::Assign(var))
    }
    /// K6: C:3067 compile_return_output (R).
    pub fn returning() -> Self {
        Self::new(Cont::Effect(Tail::Return(Ret::Named {
            loop_: None,
            in_catch: false,
        })))
    }
}

/// K2/K6: C:4715 append_effect_output and C:5144 compile_if_return_output.
/// Construction policy is supplied by J constructors, not by the output algebra.
pub trait Realizer<B: js::Js> {
    /// K1/K6: C:6658 return_compiled; convert one lowered value.
    fn leaf(&mut self, cx: Cx, value: B::E) -> Out<B>;
    /// `leaf` for a [`Free::Bare`]: no value where the value is used for its
    /// effect.
    fn bare(&mut self, cx: Cx, value: B::E) -> Out<B>;
    /// K2: C:4715 append_effect_output; join an effect and a tail's value.
    fn seq(&mut self, cx: Cx, first: B::E, second: Out<B>) -> Out<B>;
    /// A slot before the statements of a tail in effect position.
    fn hold(&mut self) -> u32;
    /// `seq` in effect position, where the tail may have pushed statements
    /// after `slot`.
    fn effect_seq(&mut self, cx: Cx, slot: u32, first: B::E, second: Out<B>) -> Out<B>;
    /// `second`, used for its effect, after the empty block of a pure
    /// conditional.
    fn after_block(&mut self, second: Out<B>) -> Out<B>;
    /// An effect as a statement before its tail.
    fn effect(&mut self, first: B::E) -> Span;
    /// K6: C:5144 compile_if_return_output; combine lowered branches.
    fn cond(&mut self, cx: Cx, test: B::E, then_: Out<B>, else_: Out<B>) -> Out<B>;
}

/// One source visit either completes an output or schedules child occurrences.
pub enum ProbePlan<R, B: js::Js> {
    /// This source node has already been lowered.
    Ready(Probed<B>),
    /// Resume after the children, without re-reading the source node.
    Children(R),
}

/// Source dispatch for the single-pass probe. Resume records contain decoded
/// operands, not source trees. The output algebra does not prescribe constructs.
pub trait ProbeRules {
    /// Decoded operands required after visiting children.
    type Resume;
    /// The implementation of the interface whose expressions the outputs hold.
    type Js: js::Js;
    /// The node that is lowered for `node` in `cx`: `node`, or a descendant
    /// that alone is left of it. Cost: O(1) here, which gives `node` back. The
    /// lowering takes one step for each short circuit it passes over, and one
    /// for each `Some` around a constant left operand of one; a node that
    /// stays costs O(1). It is asked once for each entry of the probe, and the probe
    /// enters a tree by its edges: a node passed over is not entered, and what
    /// is entered next is below the node given back, so no short circuit is
    /// passed over twice.
    fn source_node(&self, _cx: Cx, node: NodeId) -> NodeId { node }
    /// O(1): observe source entry for symbolic label scheduling. `passed`:
    /// `source_node` gave this node for a short circuit around it.
    fn source_enter(&mut self, _cx: Cx, _node: NodeId, _passed: bool) {}
    /// O(arity): compose symbolic events after one completed lowering.
    fn source_leave(&mut self, _output: &Probed<Self::Js>) {}
    /// K1: C:1529 compile_expr; inspect and lower a source node exactly once.
    fn enter(
        &mut self,
        cx: Cx,
        node: NodeId,
    ) -> Result<ProbePlan<Self::Resume, Self::Js>, super::bridge::Unsupported>;
    /// K1/K2: C:1529 compile_expr / C:4603 compile_effect_output; child order.
    fn children(&self, cx: Cx, resume: &Self::Resume, into: &mut Vec<(Cx, NodeId)>);
    /// Resolve a child continuation after preceding siblings have completed.
    /// O(1); string-switch V allocates its result after lowering the scrutinee.
    fn child_context(&self, cx: Cx, _resume: &Self::Resume, _index: usize) -> Cx { cx }
    /// K4/K2: C:2411 compile_let_binding_output / C:4603 compile_effect_output.
    /// Consume a child's result before entering its next sibling when required.
    /// O(1) here: the result is handed back as it came.
    fn child(&mut self, _cx: Cx, _resume: &Self::Resume, _index: usize, output: Probed<Self::Js>) -> Probed<Self::Js> {
        output
    }
    /// K0/K2: C:119 append / C:4715 append_effect_output; combine child outputs.
    /// Cost: implementation-specific child-output combination: consumes the supplied
    /// completed outputs and delegates realization/statement/normalizer work, never requests
    /// their source compilation again.
    fn finish(
        &mut self,
        cx: Cx,
        resume: Self::Resume,
        children: impl Iterator<Item = Probed<Self::Js>>,
    ) -> Result<Probed<Self::Js>, super::bridge::Unsupported>;
}

/// Explicit source traversal, separate from realization of deferred J operands.
pub struct SourceProbe<R, B: js::Js> {
    work: Vec<ProbeWork<R>>,
    values: Vec<Probed<B>>,
    children: Vec<(Cx, NodeId)>,
    /// Source occurrences offered to dispatch (one per incoming tree edge).
    pub steps: usize,
}
enum ProbeWork<R> {
    Enter(Cx, NodeId),
    EnterChild(Cx, NodeId, usize, usize),
    Finish(Cx, R, usize),
    Child(Cx, usize, usize),
}
impl<R, B: js::Js> Default for SourceProbe<R, B> {
    /// O(1): initialize empty reusable storage; backing buffers grow on demand.
    fn default() -> Self {
        Self { work: Vec::new(), values: Vec::new(), children: Vec::new(), steps: 0 }
    }
}
impl<R, B: js::Js> SourceProbe<R, B> {
    /// K1/K6: C:1529 compile_expr / C:5144 compile_if_return_output.
    /// A source node is entered once. Finish frames receive the saved operands
    /// and child outputs, never a request to compile the same child again.
    /// Cost: O(N + E) scheduling events for N visited source occurrences and E scheduled
    /// edges, plus enter/child/finish callback work. Pushes each child continuation once and
    /// drains completed outputs once.
    pub fn probe(
        &mut self,
        rules: &mut impl ProbeRules<Resume = R, Js = B>,
        cx: Cx,
        node: NodeId,
    ) -> Result<Probed<B>, super::bridge::Unsupported> {
        self.work.clear();
        self.values.clear();
        self.children.clear();
        let work = &mut self.work;
        let values = &mut self.values;
        let children = &mut self.children;
        work.push(ProbeWork::Enter(cx, node));
        while let Some(task) = work.pop() {
            let task = match task {
                ProbeWork::EnterChild(cx, node, parent, index) => {
                    let ProbeWork::Finish(_, resume, _) = &work[parent] else { unreachable!("parent resume") };
                    ProbeWork::Enter(rules.child_context(cx, resume, index), node)
                }
                task => task,
            };
            match task {
                ProbeWork::EnterChild(..) => unreachable!("resolved child context"),
                ProbeWork::Enter(cx, node) => {
                    self.steps += 1;
                    let entered = node;
                    let node = rules.source_node(cx, entered);
                    rules.source_enter(cx, node, node != entered);
                    match rules.enter(cx, node)? {
                        ProbePlan::Ready(value) => { rules.source_leave(&value); values.push(value); },
                        ProbePlan::Children(resume) => {
                            rules.children(cx, &resume, children);
                            let parent = work.len();
                            work.push(ProbeWork::Finish(cx, resume, children.len()));
                            for (index, (cx, node)) in children.drain(..).enumerate().rev() {
                                work.push(ProbeWork::Child(cx, parent, index));
                                work.push(ProbeWork::EnterChild(cx, node, parent, index));
                            }
                        }
                    }
                }
                ProbeWork::Child(cx, parent, index) => {
                    let ProbeWork::Finish(_, resume, _) = &work[parent] else {
                        unreachable!("parent resume frame")
                    };
                    let child = values.pop().expect("completed source child");
                    let cx = rules.child_context(cx, resume, index);
                    values.push(rules.child(cx, resume, index, child));
                }
                ProbeWork::Finish(cx, resume, count) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .expect("source probe children");
                    let value = rules.finish(cx, resume, values.drain(start..))?;
                    rules.source_leave(&value);
                    values.push(value);
                }
            }
        }
        assert_eq!(values.len(), 1);
        Ok(values.pop().expect("source probe output"))
    }
}

#[derive(Clone, Copy, Default, serde::Serialize)]
pub(crate) struct SwitchStats {
    pub source_visits: usize,
    pub fingerprint_visits: usize,
    pub comparisons: usize,
    pub compared_pairs: usize,
    pub location_visits: usize,
    /// Steps of the record of the seal's walk (`Scope::close_steps`).
    pub close_steps: usize,
    /// Statements copied into lists (`StatementStack::copied`): a moved
    /// statement is copied once per move.
    pub statements_copied: usize,
    /// References to JavaScript globals the lowering marked to print as
    /// `globalThis.name`, and the steps of that decision
    /// (`globals::decide`).
    pub globals_qualified: usize,
    pub global_steps: usize,
    /// Step A against the legacy tail-call pass (`shadow::compare_decisions`),
    /// zero until check mode compares.
    #[serde(flatten)]
    pub decisions: DecisionStats,
    /// The naming log's replay against the naming pass on the lowering's
    /// program (THREE_TREES 11.4, "T5 part B as redesigned" (d)), zero
    /// until check mode compares.
    #[serde(flatten)]
    pub names: crate::emit::NameStats,
    /// What the replay did.
    #[serde(flatten)]
    pub replayed: names::Replayed,
    /// Nodes `names::adopt` read (`Log::adopted_nodes`).
    pub adopted_nodes: usize,
    /// The steps of the naming log (`Log::steps`) and of its replay
    /// (`Replayed::steps`), without those of the tables.
    pub name_log_steps: usize,
    pub name_replay_steps: usize,
    /// One when check mode compared the names, one in `names_uncompared`
    /// when the pass does not support the unit.
    pub names_compared: usize,
    pub names_uncompared: usize,
    /// What the seal of the replay's walk rewrote, per rule.
    #[serde(flatten)]
    pub sealed: seal::Sealed,
    /// The splice of the unit.
    #[serde(flatten)]
    pub splice: splice::Spliced,
    /// The record rests of the unit, zero in one without.
    #[serde(flatten)]
    pub rested: rest::Rested,
    /// The block projections of the unit.
    #[serde(flatten)]
    pub projected: project::Projected,
    /// The shake of the unit.
    #[serde(flatten)]
    pub shaken: shake::Shaken,
}

/// The decisions of the splice (`splice::Record`) compared with those of the
/// legacy tail-call pass on the same program after the flatten pass, by
/// declared identifier (THREE_TREES 11.4, "T4c
/// design" (a) and (b)).
#[derive(Clone, Copy, Default, serde::Serialize)]
pub(crate) struct DecisionStats {
    /// Declarations the lowering decided, each counted once.
    pub decision_rows: usize,
    /// Identifiers the legacy pass gives a status.
    pub decision_legacy: usize,
    /// Rows whose identifier the legacy pass does not see declared.
    pub decision_extra: usize,
    /// Identifiers of the legacy pass without a row.
    pub decision_missing: usize,
    /// Identifiers with more than one row: copies that print alike.
    pub decision_copied: usize,
    /// Identifiers whose `built`, summed over their rows, is not the count
    /// the legacy pass reads.
    pub decision_count_differences: usize,
    /// Rows whose status is not the legacy status of their identifier.
    pub decision_status_differences: usize,
    /// Rows with the legacy status whose inline candidacy (a recorded site)
    /// is not the legacy pass's.
    pub decision_site_differences: usize,
    /// Rows the lowering would inline, and identifiers the legacy pass
    /// keeps for inlining.
    pub decision_inline: usize,
    pub decision_legacy_inline: usize,
}

pub(crate) struct Lowered<B: js_stmt::JsStmt = crate::bir::j::rows::Rows> {
    /// The implementation, and the root block: what the builder prints. Rows are
    /// read from `program`.
    pub js: B,
    pub root: B::S,
    pub program: super::bridge_j::Imported,
    /// Read by the rule tests against the legacy output's flag.
    #[cfg(test)]
    pub finished: Finished,
    /// The exported variables, in export order (`export.rs`).
    pub exports: Vec<VarId>,
    /// The modules of the program, in the order they are imported in
    /// (`State::modules`).
    pub modules: Vec<crate::bir::ImportId>,
    /// Those that something asked for, each once, in the order of the first
    /// request (`State::asked_modules`); for check mode.
    pub asked_modules: Vec<crate::bir::ImportId>,
    /// The first error of the program (`State::report`).
    pub error: Option<(crate::lambda::LamLoc, crate::lambda::lam_compile::ProgramError)>,
    pub switch_stats: SwitchStats,
    /// The names of the naming log's replay (`names::replay`) by import
    /// and the cached bounds; the names by variable are the arena's
    /// `Vars::printed`. Compared with the pass in check mode, not printed.
    /// What the replay did is in `SwitchStats::replayed`.
    pub printed: crate::emit::Printed,
    /// The unit before its lists were sealed and spliced
    /// (`Options::keep_unsealed`).
    pub unsealed: Option<Result<crate::js_ir::arena::JsDepsProgram, Unsupported>>,
}

impl<B: js_stmt::JsStmt> Lowered<B> {
    /// The identifiers of `exports`, for check mode. Cost: one read per export
    /// and the list.
    pub(crate) fn exported_idents(&self) -> Vec<Ident> {
        self.exports.iter().map(|var| self.program.idents[var.index()]).collect()
    }
}

/// N1: C:663 compile_deps_program_in_arena; one fresh J arena for this migration cut.
#[cfg(test)]
pub(crate) fn lower(
    input: super::bridge::ForLowering,
    locations: Option<&mut crate::lambda::LamLocTable>,
    direct: bool,
) -> Result<Lowered, Unsupported> {
    unit::lower(input, Options { locations, direct, ..Options::default() })
}

/// What a unit is lowered with beside its Lambda.
pub(crate) struct Options<'a> {
    /// The source locations, for a source map. A body inlined from another
    /// module adds its own.
    pub locations: Option<&'a mut crate::lambda::LamLocTable>,
    /// The summaries of other modules (H2: C:1266
    /// compile_external_field_apply).
    pub resolver: Option<&'a crate::js_ir::ModulePathResolver>,
    /// The direct mode of invariant P1.
    pub direct: bool,
    pub cross_module_inline: bool,
    pub check_div_by_zero: bool,
    pub jsx_preserve: bool,
    /// Export the unit once more, before its lists are sealed
    /// (`Lowered::unsealed`): check mode compares the decisions of the splice
    /// with those the legacy pass takes on the program before it
    /// (`shadow::compare_decisions`). One step per node exported.
    pub keep_unsealed: bool,
    /// The modules the passes before the lowering asked for, in order
    /// (`State::registered_modules`).
    pub registered: &'a [crate::js_ir::ModuleId],
    /// What the passes before the lowering know of each identifier, for the
    /// arity of a callee (`State::callee_arity`).
    pub ident_tbl: Option<&'a crate::lambda::lam_stats::IdentTable>,
    /// The modules the source names (`required_modules`,
    /// compiler/core/lam_compile_main.ml:257-268).
    pub mentioned: Option<&'a ahash::AHashSet<crate::js_ir::ModuleId>>,
}
impl Options<'_> {
    /// The same options for one more lowering. O(1).
    pub(crate) fn reborrow(&mut self) -> Options<'_> {
        Options {
            locations: self.locations.as_deref_mut(),
            ..*self
        }
    }
}
impl Default for Options<'_> {
    /// Cost: O(1).
    fn default() -> Self {
        Self { locations: None, resolver: None, direct: false, cross_module_inline: false, check_div_by_zero: true, jsx_preserve: false, keep_unsealed: false, registered: &[], ident_tbl: None, mentioned: None }
    }
}

/// [`lower`] with every option. Cost: that of `unit::lower`.
pub(crate) fn lower_with(input: super::bridge::ForLowering, options: Options<'_>) -> Result<Lowered, Unsupported> {
    unit::lower(input, options)
}

/// [`lower_with`] on the implementation `js`.
/// Cost: that of `unit::lower`.
pub(crate) fn lower_on<B: js_stmt::JsStmt>(js: B, input: super::bridge::ForLowering, options: Options<'_>) -> Result<Lowered<B>, Unsupported> {
    unit::lower_on(js, input, options)
}

/// One immutable summary acquisition per imported module; indexed by ImportId.
enum ModuleConstants {
    Unread,
    Missing,
    Present(std::sync::Arc<ahash::AHashMap<String, crate::cmi::persistent_env::CmjExportConstant>>),
}

/// The unit's lowering state. `'a` is the lifetime of the inputs the unit
/// only reads and its caller owns: the location table and the module resolver.
struct State<'a, B: js_stmt::JsStmt = crate::bir::j::rows::Rows> {
    /// The implementation of the lowering's interface (THREE_TREES 11.4,
    /// "T6: the interface"): the JavaScript the lowering writes.
    js: B,
    /// `Options::keep_unsealed`.
    keep_unsealed: bool,
    tail_arguments: usize,
    tail_parameters: usize,
    tail_sort_comparisons: usize,
    tail_body_statements: usize,
    tail_frames: Vec<tail::Frame>,
    tail_functions: Vec<Option<LoopRef>>,
    tail_copies: Vec<Option<VarId>>,
    tail_assignments: Vec<B::S>,
    tail_name: String,
    call_reversed: Vec<NodeId>,
    /// A module/member pair has no canonical dense handle; individual component handles do not index their sparse Cartesian product.
    call_arity_index: std::collections::HashMap<(crate::bir::ImportId, crate::bir::StrId), Option<i32>>,
    /// The storage of the naming log's replay (`replay_names`).
    names: names::Storage<B>,
    calls: Vec<Option<call::Plan>>,
    tail_order: Vec<VarId>,
    rec_members: Vec<rec::Member<B::S, B::L>>,
    rec_steps: usize,
    switches: Vec<Option<switch::Plan<B::E>>>,
    variants: Vec<Option<variant::Plan<B::E>>>,
    named_metadata: variant::Metadata,
    switch_spelling: String,
    untagged: Vec<Option<untagged::Plan<B::S, B::E>>>,
    untagged_storage: untagged::Storage<B::S, B::E>,
    untagged_dispatch: crate::bir::untagged_plan::Plan<u32>,
    switch_facts: Vec<switch::Facts>,
    switch_work: Vec<(NodeId, bool)>,
    group_indices: Vec<usize>,
    group_nodes: Vec<NodeId>,
    /// Structural body equivalence joins different NodeIds, so no existing node index identifies an equality group.
    group_table: hashbrown::HashTable<usize>,
    group_order: Vec<usize>,
    group_heads: Vec<usize>,
    switch_output_nodes: Vec<Option<B::S>>,
    switch_output_clauses: Vec<crate::bir::ClauseMeta>,
    switch_group_steps: usize,
    switch_hash_bytes: Vec<u8>,
    switch_constant_work: Vec<(crate::bir::ConstId, crate::bir::ConstId)>,
    switch_pairs: Vec<(NodeId, NodeId)>,
    switch_primitive_hashes: Vec<u64>,
    switch_constant_hashes: Vec<u64>,
    switch_comparisons: usize,
    switch_compared: usize,
    switch_visits: usize,
    source: Bir,
    arena: Bir,
    idents: Vec<Ident>,
    statements: StatementStack<B>,
    free: FreePool<B>,
    traversal: SourceProbe<expr::Resume, B>,
    list_block_info: Option<crate::bir::JsId>,
    constant_steps: usize,
    constant_text: String,
    constant_encoding: String,
    constant_work: Vec<konst::Work>,
    constant_values: Vec<(B::E, bool)>,
    argument_outputs: Vec<Out<B>>,
    argument_values: Vec<B::E>,
    ffi_suffix: Vec<ffi_args::LaterLiteral>,
    ffi_params: Vec<usize>,
    source_steps: usize,
    invalid_module_paths: Vec<bool>,
    awaited_units: Vec<bool>,
    /// The modules in the order in which they were first asked for, each once:
    /// another module where its exports were first read, an external module
    /// where its first reference was lowered, and the modules of dynamic
    /// imports (compiler/core/lam_compile_env.ml:65-95, 146-153). They are
    /// imported also when no reference is left, and statically or not as
    /// their entry says. Last, when the unit is lowered, come those that
    /// only the source names (`Options::mentioned`).
    registered_modules: Vec<crate::bir::ImportId>,
    /// How many of `registered_modules` something asked for: those before the
    /// ones that only the source names.
    asked_modules: usize,
    /// What the passes know of each identifier (`Options::ident_tbl`).
    ident_tbl: Option<&'a crate::lambda::lam_stats::IdentTable>,
    /// The arity of each callee that is neither a variable nor a member: a
    /// call, a function or a branch (`State::callee_arity`). Hashed because
    /// almost no unit has one: a dense table would cost every unit a row per
    /// node.
    callee_arities: std::collections::HashMap<NodeId, crate::lambda::lam_arity::Arity>,
    callee_modules: Vec<crate::bir::ImportId>,
    import_storage: import::Storage,
    external_references: Vec<Option<crate::bir::ImportId>>,
    external_globals: Vec<Option<VarId>>,
    external_pending: Vec<(u32, B::E)>,
    external_values: Vec<B::E>,
    inline_globals: Vec<Ident>,
    inline_foreign: Vec<Ident>,
    /// Imported export templates are keyed by sparse module/member pairs, which have no existing dense template identity.
    inline_templates: std::collections::HashMap<(crate::bir::ImportId, crate::bir::StrId), call::InlineTemplate>,
    inline_param_stats: Vec<super::l::beta::ParamStats>,
    inline_engine: super::engine::Reuse,
    inline_imports: usize,
    inline_reductions: usize,
    inline_scratch: crate::bir::l::beta::Scratch,
    source_copy: call::SourceCopy,
    external_bindings: Vec<[Option<VarId>; 2]>,
    module_constants: Vec<ModuleConstants>,
    direct: bool,
    next_order: u32,
    /// How many variables the unit has in Lambda: one from here on is made by the
    /// lowering.
    source_variables: u32,
    /// The lowering built a record rest (`State::record_rest`): the unit has
    /// a walk of `rest::materialize`.
    has_rest: bool,
    resolver: Option<&'a crate::js_ir::ModulePathResolver>,
    cross_module_inline: bool,
    check_div_by_zero: bool,
    error: Option<(crate::lambda::LamLoc, crate::lambda::lam_compile::ProgramError)>,
    locations: Option<&'a mut crate::lambda::LamLocTable>,
    switch_locations: Vec<location::Fact>,
    location_work: Vec<(NodeId,bool)>,
    location_steps: usize,
    sequence_steps: usize,
    evaluation: args::Evaluation<B::E, B::S>,
    object_scratch: record::Scratch<B::E>,
    primitive_steps: usize,
    /// Reused by the J rules that push onto a vector.
    scratch: Vec<NodeId>,
    /// 4.1: the jump table, indexed by catch header; grown where a catch is
    /// entered and the unit has more headers than entries.
    jumps: Vec<exit::Jump>,
    /// The handlers of the catches being lowered, a stack of flattened tables.
    catch_table: Vec<(NodeId, crate::bir::CatchId)>,
    catches: Vec<Option<exit::Plan>>,
    tries: Vec<try_::Plan<B::L>>,
    loops: Vec<loops::Plan<B::L, B::E>>,
    next_loop_label: u32,
    /// The top-level group that is entered next, when `unit::lower` hands the
    /// rest of the unit over in one piece.
    next_group: Option<NodeId>,
    /// `Imported::joined_statements`.
    joined_statements: u32,
    /// The next of the statements that end the program as one group, and how
    /// many times it is still joined.
    joined: Option<(NodeId, u32)>,
    labels: label::Schedule,
    try_form_reads: usize,
    catch_work: Vec<NodeId>,
    /// The label in Lambda of each catch that has another one here, because
    /// inlining or the lowering copied it with its label (`Imported::labels`).
    source_labels: std::collections::BTreeMap<u32, u32>,
    /// By the catch that has the label of the Lambda as its own: whether a
    /// catch of that label is in the chain being flattened.
    pending: Vec<bool>,
    /// By the same catch: the `jump_scope` in which its label is visible, 0 if
    /// it is in none.
    visible_labels: Vec<u32>,
    /// What each entry of `catch_table` replaced in `visible_labels`.
    hidden_labels: Vec<(crate::bir::CatchId, u32)>,
    /// The function body whose jump labels are visible, by the plan of its
    /// outermost catch, plus one.
    jump_scope: u32,
    /// `HAS_EXIT` reads that decided a flattening or a form.
    catch_flag_reads: usize,
    /// Handler nodes read to find the label of an exit (4.1 step 1).
    catch_walk_steps: usize,
    /// The variable of each export, in export order, as the importer recorded
    /// them (`export.rs`).
    exported: Vec<VarId>,
}
impl<B: js_stmt::JsStmt> State<'_, B> {
    /// N1: C:481 new, with the implementation `js` of the interface. Transfer cold pools, while source hot nodes/list operands
    /// remain readable. Variables retain source identities, never global stamps.
    /// Cost: O(N + V + F + G) initialization for source nodes, variables, function headers
    /// and globals, plus untagged::prepare and variant::import_switches metadata work. Reserves
    /// output node/list/switch domains from imported counts; moves cold pools rather than
    /// cloning them.
    fn with(mut input: super::bridge::Imported, mut js: B) -> Self {
        let source_nodes = input.arena.nodes.len();
        let source_operands = input.arena.lists.slot_count();
        // The operand stack holds the operands of the list constructors that
        // are being collected: no more than the unit has source operands,
        // and at least the few a constant or a runtime call pushes. Its one
        // allocation.
        js.reserve(source_operands.max(64));
        let mut arena = Bir::default();
        arena.begin_bulk();
        arena.pools = std::mem::take(&mut input.arena.pools);
        arena.vars.funcs = std::mem::take(&mut input.arena.vars.funcs);
        arena.vars.function_params = std::mem::take(&mut input.arena.vars.function_params);
        // Import already knows the source-node and switch-arm counts. Reserve
        // the output's parallel node columns together; switch arms can emit
        // target-reference, assignment, expression statement, block and break
        // nodes in addition to their source body, plus per-switch scaffolding.
        // Inlining/FFI expansion may exceed this initial capacity.
        let switch_arms = arena.pools.switch_keys.len() + arena.pools.switches.len();
        let output_nodes = source_nodes + 5 * arena.pools.switch_keys.len()
            + 16 * arena.pools.switches.len() + 8;
        // Mixed dispatch can emit both literal and payload clause runs.
        arena.pools.switch_clauses.reserve_exact(2 * switch_arms);
        arena.pools.switch_keys.reserve_exact(switch_arms + 16 * arena.pools.switches.len());
        arena.lists.reserve_slots(2 * source_operands + 4 * arena.pools.switch_keys.len() + 8);
        arena.nodes.reserve_exact(output_nodes);
        arena.parents.reserve_exact(output_nodes);
        arena.weights.reserve_exact(output_nodes);
        arena.capture_chain.reserve_exact(output_nodes);
        arena.j_duplicable.reserve_exact(output_nodes);
        #[cfg(debug_assertions)]
        arena.checked_children.reserve_exact(output_nodes);
        // Each imported apply header can produce one ordinary JS call payload.
        // Reserve that known count; primitives/inlining retain safe growth.
        arena.pools.js.reserve_exact(arena.pools.apply.len());
        arena.cover_headers();
        // Imported binders, export bindings and one result binding per switch.
        let output_vars = input.arena.vars.len() + input.exports.len() + arena.pools.switches.len();
        arena.capture_binders.reserve_exact(output_vars);
        arena.bulk_binders.reserve_exact(output_vars);
        arena.vars.j_origin.reserve_exact(output_vars);
        arena.vars.name.reserve_exact(output_vars);
        arena.vars.order.reserve_exact(output_vars);
        arena.vars.flags.reserve_exact(output_vars);
        arena.vars.uses.reserve_exact(output_vars);
        arena.vars.binder.reserve_exact(output_vars);
        arena.vars.fact.reserve_exact(output_vars);
        arena.vars.printed.reserve_exact(output_vars);
        for i in 0..input.arena.vars.len() {
            let var = VarId(i as u32);
            let made = arena.new_var_id(input.arena.vars.name(var), input.arena.vars.order(var));
            assert_eq!(made, var);
            arena.vars.flags[i] = input.arena.vars.flags[i];
            arena.vars.j_origin[i] = input.arena.vars.origin(var);
            // A variable of the input that is a JavaScript global has the
            // flag from here on, as one the lowering makes has it where it
            // is made: a reference to it is one the external-shadow
            // decision decides (THREE_TREES 11.4, "T6r", decision 30).
            if input.idents.get(i).is_some_and(globals::is_js_global) {
                arena.mark_js_global(var);
            }
        }
        let mut scope = scope::Scope::with_capacity(arena.vars.len(), output_vars, arena.vars.funcs.len());
        scope.decisions.reserve_exact(output_vars);
        // Reference sites are indexed by emitted nodes, not by source binders.
        scope.sites.reserve_exact(output_nodes);
        arena.js_scope = Some(scope);
        arena.pools.j_modules = input
            .globals
            .iter()
            .map(|&id| crate::js_ir::ModuleId {
                id,
                kind: crate::js_ir::op::Kind::Ml,
                dynamic_import: false,
            })
            .collect();
        let source_variables = input.arena.vars.len() as u32;
        let next_order = (0..input.arena.vars.len())
            .map(|i| input.arena.vars.order(VarId(i as u32)))
            .max().unwrap_or(0).checked_add(1).expect("identifier order capacity");
        let (untagged_storage, untagged_dispatch) = untagged::prepare(&mut arena);
        let mut named_metadata = variant::Metadata::default();
        variant::import_switches(&mut arena, &mut named_metadata);
        let needs_hashes = switch_arms != 0 || !arena.pools.catches.is_empty();
        Self {
            js,
            evaluation: args::Evaluation::default(),
            object_scratch: record::Scratch::default(),
            keep_unsealed: false,
            tail_arguments: 0, tail_parameters: 0, tail_sort_comparisons: 0, tail_body_statements: 0,
            tail_frames: Vec::new(), tail_functions: Vec::new(), tail_copies: Vec::new(),
            tail_assignments: Vec::new(), tail_name: String::new(), call_reversed: Vec::new(), call_arity_index: Default::default(), calls: Vec::new(), tail_order: Vec::new(),
            rec_members: Vec::new(), rec_steps: 0,
            switch_facts: vec![switch::Facts::default(); input.arena.nodes.len()],
            switches: Vec::new(), variants: Vec::new(), named_metadata, switch_spelling: String::new(), untagged: Vec::new(), untagged_storage, untagged_dispatch, switch_work: Vec::new(), switch_pairs: Vec::new(),
            group_indices: Vec::with_capacity(2 * switch_arms),
            group_nodes: Vec::with_capacity(switch_arms),
            group_table: hashbrown::HashTable::with_capacity(switch_arms),
            group_order: Vec::with_capacity(switch_arms), group_heads: Vec::with_capacity(switch_arms),
            switch_output_nodes: Vec::new(), switch_output_clauses: Vec::new(), switch_group_steps: 0,
            switch_hash_bytes: Vec::new(), switch_constant_work: Vec::new(),
            switch_primitive_hashes: Vec::with_capacity(if needs_hashes { arena.pools.prims.len() } else { 0 }),
            switch_constant_hashes: Vec::with_capacity(if needs_hashes { arena.pools.consts.len() } else { 0 }),
            switch_comparisons: 0, switch_compared: 0, switch_visits: 0,
            invalid_module_paths: vec![false; input.arena.nodes.len()],
            awaited_units: vec![false; input.arena.vars.len()],
            registered_modules: Vec::new(), asked_modules: 0, ident_tbl: None, callee_arities: Default::default(), callee_modules: Vec::new(), import_storage: Default::default(),
            external_references: Vec::new(),
            external_globals: Vec::new(),
            external_pending: Vec::new(),
            external_values: Vec::new(),
            inline_globals: Vec::new(), inline_foreign: Vec::new(), inline_templates: Default::default(),
            inline_param_stats: Vec::new(), inline_engine: Default::default(), inline_imports: 0, inline_reductions: 0,
            inline_scratch: Default::default(), source_copy: Default::default(),
            external_bindings: Vec::new(),
            module_constants: (0..arena.pools.j_modules.len()).map(|_| ModuleConstants::Unread).collect(),
            source: input.arena,
            arena,
            idents: input.idents,
            statements: StatementStack::with_capacity(output_nodes),
            free: FreePool::with_source_capacity(source_nodes),
            traversal: SourceProbe {
                // Each pending child has an entry and a continuation event.
                work: Vec::with_capacity(2 * source_nodes),
                values: Vec::with_capacity(source_nodes),
                children: Vec::with_capacity(source_nodes),
                steps: 0,
            },
            list_block_info: None, constant_steps: 0, constant_text: String::new(), constant_encoding: String::new(), constant_work: Vec::new(), constant_values: Vec::new(),
            argument_outputs: Vec::with_capacity(source_operands),
            argument_values: Vec::with_capacity(source_operands),
            ffi_suffix: Vec::new(), ffi_params: Vec::new(),
            source_steps: 0,
            direct: false,
            has_rest: false,
            next_order,
            source_variables,
            resolver: None,
            cross_module_inline: false,
            check_div_by_zero: true,
            error: None,
            locations: None,
            switch_locations: Vec::new(), location_work: Vec::new(), location_steps: 0,
            sequence_steps: 0,
            primitive_steps: 0,
            scratch: Vec::new(),
            jumps: Vec::new(),
            catch_table: Vec::new(),
            catches: Vec::new(),
            tries: Vec::new(),
            loops: Vec::new(),
            next_loop_label: 0,
            next_group: None,
            joined_statements: input.joined_statements,
            joined: None,
            labels: label::Schedule::with_source_capacity(source_nodes),
            try_form_reads: 0,
            catch_work: Vec::new(),
            source_labels: input.labels,
            pending: Vec::new(), visible_labels: Vec::new(), hidden_labels: Vec::new(), jump_scope: 0,
            catch_flag_reads: 0,
            catch_walk_steps: 0,
            exported: input.exports,
            names: names::Storage::default(),
        }
    }
}
#[cfg(test)]
impl<'a> State<'a> {
    /// [`State::with`] on J rows. Cost: that of `with`.
    fn new(input: super::bridge::Imported) -> Self {
        Self::with(input, crate::bir::j::rows::Rows::default())
    }
}
impl<B: js_stmt::JsStmt> State<'_, B> {
    /// K1: C:1529 compile_expr. Direct mode is the bounded P1 oracle: convert
    /// leaves immediately instead of allocating deferred expression records.
    /// Cost: O(1): one leaf output, or one deferred record.
    fn probe_leaf(&mut self, cx: Cx, value: B::E) -> Probed<B> {
        if self.direct && !cx.probing {
            Probed::Out(self.leaf(cx, value))
        } else {
            Probed::Free(self.free.push(Free::Leaf(value)))
        }
    }
    /// [`Self::probe_leaf`] of a function, a variable, a constant or a member
    /// of another module (`Free::Bare`). Cost: O(1).
    fn probe_bare(&mut self, cx: Cx, value: B::E) -> Probed<B> {
        if self.direct && !cx.probing {
            Probed::Out(self.bare(cx, value))
        } else {
            Probed::Free(self.free.push(Free::Bare(value)))
        }
    }
    /// H13: A:28 delay_safe; K1: C:1529 compile_expr. The supported literal,
    /// variable, module and function expressions are strictly pure by construction.
    /// Delay safety reads child flags or the variable's final ASSIGNED/JS_GLOBAL facts.
    /// For the tests: the lowering makes its leaves through the interface.
    #[cfg(test)]
    fn pure_expression(&mut self, view: View<'_>, aux: u16) -> NodeId {
        super::j::pure_expression(&mut self.arena, view, aux)
    }
    /// K1: C:1529 compile_expr. SourceProbe owns the depth-independent traversal.
    /// Cost: SourceProbe::probe cost: O(N + E) traversal events plus lowering callbacks;
    /// lends and restores the retained traversal buffers without an additional source walk.
    fn probe(&mut self, cx: Cx, node: NodeId) -> Result<Probed<B>, Unsupported> {
        let mut traversal = std::mem::take(&mut self.traversal);
        let before = traversal.steps;
        let output = traversal.probe(self, cx, node);
        self.source_steps += traversal.steps - before;
        self.traversal = traversal;
        if output.is_ok() { self.finish_labels(); }
        output
    }
    /// K2/K6: C:4715 append_effect_output / C:5144 compile_if_return_output.
    /// Cost: that of `FreePool::realize`; the pool is moved out and back,
    /// two moves of its 80 bytes, no allocation.
    fn realize(&mut self, cx: Cx, probed: Probed<B>) -> Out<B> {
        let mut free = std::mem::take(&mut self.free);
        let out = free.realize(cx, probed, self);
        self.free = free;
        out
    }
    /// K0: append_output drops the tail of finished output. Release its J
    /// ownership as well as truncating its statement run. O(s + released nodes)
    /// for a discarded suffix; O(1) otherwise. No temporary statement vector.
    ///
    /// `value` is the value of the appended output: `None`, or the value
    /// the caller moved out of `second`. Its owner is this function: when
    /// `first` finished it is released with what `second` still holds, so
    /// a node is released once whichever of the two has it.
    fn append_outputs(&mut self, first: Out<B>, mut second: Out<B>, mut value: Option<B::E>) -> Out<B> {
        if first.finished == Finished::True {
            for statement in self.statements.take_run(second.stmts) { self.js.release_stmt(&mut self.arena, statement); }
            if let Some(value) = second.value.take() { self.js.release(&mut self.arena, value); }
            if let Some(value) = value.take() { self.js.release(&mut self.arena, value); }
        }
        self.statements.append(first, second, value)
    }

    /// `append_output` (compiler/core/js_output.ml:119) of the bindings
    /// `first` and their body: behind finished bindings the value is
    /// `undefined`. Cost: that of `append_outputs`.
    fn append_body(&mut self, cx: Cx, first: Out<B>, mut body: Out<B>) -> Out<B> {
        let value = body.value.take();
        let finished = first.finished == Finished::True && matches!(cx.cont, Cont::Value(_));
        let mut out = self.append_outputs(first, body, value);
        if finished {
            out.value = Some(self.js.undefined(&mut self.arena, false));
        }
        out
    }

    /// N1: C:663 compile_deps_program_in_arena, the unit: what its
    /// last value does, then its exports (`export.rs`). Cost: that of
    /// `end_value`, `export` and `finish`.
    fn complete_unit(mut self, probed: Probed<B>) -> Lowered<B> {
        let out = self.realize(Cx::value(), probed);
        self.end_value(out.value);
        let start = Span { start: out.stmts.start, len: 0 };
        let run = self.statements.since(start);
        self.export(run, out.finished);
        let run = self.statements.since(start);
        let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
        self.finish(list, out.finished)
    }

    /// Report `error` at `loc`. OCaml stops at the first error, so a later one
    /// is dropped; the lowering goes on and its program is not printed. The
    /// source is lowered in the order OCaml compiles it. Cost: O(1).
    fn report(&mut self, loc: crate::lambda::LamLoc, error: crate::lambda::lam_compile::ProgramError) {
        self.error.get_or_insert((loc, error));
    }

    /// The output of one construct in `cx`, for the rule tests: the value is
    /// carried by a plain sentinel SExp after the statements.
    /// Nothing is exported, so the shake keeps what it would remove.
    #[cfg(test)]
    fn complete(mut self, cx: Cx, probed: Probed<B>) -> Lowered<B> {
        self.names.shake.keep = true;
        self.complete_shaken(cx, probed)
    }

    /// As `complete`, of what the shake leaves.
    #[cfg(test)]
    fn complete_shaken(mut self, cx: Cx, probed: Probed<B>) -> Lowered<B> {
        let out = self.realize(cx, probed);
        let value = out.value.unwrap_or_else(|| {
            let mut undefined = self.js.undefined(&mut self.arena, false);
            self.js.assume_strict(&mut self.arena, &mut undefined);
            undefined
        });
        let statement = self.js.exp(&mut self.arena, value);
        self.statements.push(statement);
        let run = self.statements.since(Span {
            start: out.stmts.start,
            len: 0,
        });
        let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
        self.finish(list, out.finished)
    }

    /// The root block over the top-level list in flight, which is consumed.
    /// One step per statement of the list and one write per catch of the
    /// unit.
    fn finish(mut self, list: B::L, _finished: Finished) -> Lowered<B> {
        // The rest of the unit's finish reads the root by its id: the bulk
        // finish and the importer take a row until T6s, the replay of the
        // names until T6r.
        let mut block = self.js.block_of(&mut self.arena, list);
        let root = NodeId(self.js.stmt_id(&self.arena, &block));
        // The headers keep their labels and parameters; the exits they count
        // stay in the source, which reads the counts while a function of
        // another module is inlined. One write per catch of the unit.
        for header in &mut self.arena.pools.catches {
            header.uses = 0;
        }
        self.js.complete(&mut self.arena, &block);
        // THREE_TREES 11.4, "T4g: the splice": the lists are sealed first,
        // so the bindings around a reference are final where the shadowed
        // globals are decided and the names given.
        let unsealed = self.keep_unsealed.then(|| {
            let imported = super::bridge_j::Imported::from_lowering(std::mem::take(&mut self.arena), root, std::mem::take(&mut self.idents));
            let exported = super::bridge_j::export_js(&imported);
            (self.arena, self.idents) = (imported.arena, imported.idents);
            exported
        });
        self.names.reserve_seal(&self.arena);
        {
            let names::Storage { walk, plan, sealed, scratch, rest, .. } = &mut self.names;
            splice::seal(&mut self.js, &mut self.arena, &mut block, plan, sealed, (&mut *walk, &mut scratch.staged));
            plan.decide(&self.arena);
            splice::substitute(&mut self.js, &mut self.arena, plan, (&mut *walk, &mut scratch.staged));
            rest.done = rest::Rested::default();
            if self.has_rest {
                let fresh = rest::Fresh { idents: &mut self.idents, next_order: &mut self.next_order };
                rest::materialize(&mut self.js, &mut self.arena, &mut block, plan, rest, fresh, (walk, &mut scratch.staged));
            }
            let fresh = rest::Fresh { idents: &mut self.idents, next_order: &mut self.next_order };
            project::project(&mut self.js, &mut self.arena, plan, fresh);
            self.js.write_reads(&mut self.arena);
        }
        // The external shadow is decided for the program with what the shake
        // removes; everything after it is computed from what is left
        // (THREE_TREES 11.4, "T4f: the shake").
        globals::decide(&mut self.arena, &self.idents);
        {
            let names::Storage { plan, shake, .. } = &mut self.names;
            shake::shake(&mut self.js, &mut self.arena, &mut block, plan, shake);
        }
        let mut modules = self.modules();
        let mut asked_modules = std::mem::take(&mut self.registered_modules);
        asked_modules.truncate(self.asked_modules);
        // In a unit where a binding can print with the name of a global, which
        // references are qualified, before the free lists are made of what
        // each reads. Almost no unit is one (`Globals::active`).
        let mut replayed = names::Replayed::default();
        if self.arena.js_scope.as_ref().expect("lowering scope").globals.active {
            let global_this = self.global_variable("globalThis");
            let names::Storage { tables, scratch, plan, shake, .. } = &mut self.names;
            replayed = names::qualify(&mut self.js, &mut self.arena, &mut block, (&self.idents[..], &shake.removed[..], global_this), (tables, scratch, plan));
        }
        names::settle(&self.js, &mut self.arena, &self.idents);
        self.names.reserve(&self.arena);
        let mut printed = crate::emit::Printed::default();
        replayed += self.replay_names(&mut block, &modules, &mut printed);
        self.keep_first_named(&block, &mut modules, &mut printed);
        let sealed = self.names.sealed();
        debug_assert_eq!(self.js.stmt_id(&self.arena, &block), root.0, "the root keeps its id through the replay");
        let (adopted_nodes, name_log_steps) = self.arena.js_scope.as_ref()
            .map_or((0, 0), |scope| (scope.names.adopted_nodes, scope.names.steps));
        let (close_steps, globals_qualified, global_steps) = self.arena.js_scope.as_ref()
            .map_or((0, 0, 0), |scope| (scope.close_steps, scope.globals.qualified, scope.globals.steps));
        Lowered {
            js: self.js,
            root: block,
            program: super::bridge_j::Imported::from_lowering(self.arena, root, self.idents),
            #[cfg(test)]
            finished: _finished,
            exports: self.exported,
            modules,
            asked_modules,
            error: self.error,
            switch_stats: SwitchStats {
                source_visits: self.source_steps,
                fingerprint_visits: self.switch_visits,
                comparisons: self.switch_comparisons,
                compared_pairs: self.switch_compared,
                location_visits: self.location_steps,
                close_steps,
                statements_copied: self.statements.copied,
                globals_qualified,
                global_steps,
                decisions: DecisionStats::default(),
                names: crate::emit::NameStats::default(),
                replayed,
                adopted_nodes,
                name_log_steps,
                name_replay_steps: replayed.steps(),
                names_compared: 0,
                names_uncompared: 0,
                sealed,
                splice: self.names.plan.done,
                rested: self.names.rest.done,
                projected: self.names.plan.projections.done,
                shaken: self.names.shake.done,
            },
            printed,
            unsealed,
        }
    }

    /// The modules of the unit as the shake left it, in the order they are
    /// imported in (lam_compile_main.ml:425-450): those a reference is left to
    /// that is no dynamic import (js_fold_basic.ml:31-49; a reference in a
    /// declaration that is not printed counts), and those with an effect that
    /// were asked for or that the source names
    /// ([`State::registered_modules`]). The first of two entries of one module
    /// stays, which says whether it is imported statically
    /// (`Lam_module_ident.Cmp` does not compare that).
    ///
    /// A module of the source and a runtime module of the same name are one
    /// module when they are one file, else two (OCaml has one import for
    /// both and the program does not run). `Scope::printed_import` has the
    /// entry each prints as.
    ///
    /// Cost: one read per imported module, one question to the resolver per
    /// module asked for that has no reference left, two for such a pair; a sort
    /// of the list.
    fn modules(&mut self) -> Vec<crate::bir::ImportId> {
        use crate::bir::ImportId;
        use std::cmp::Ordering;
        let resolver = self.resolver;
        let effect = |module: &crate::js_ir::ModuleId| match resolver {
            Some(resolver) => resolver.module_side_effect_reason(module).is_some(),
            None => !matches!(module.kind, crate::js_ir::Kind::Runtime),
        };
        let is_used = |uses: &[u32], import: ImportId| uses.get(import.index()).is_some_and(|&uses| uses > 0);
        let modules = &self.arena.pools.j_modules;
        let uses = &self.arena.js_scope.as_ref().expect("lowering scope").import_uses;
        let mut list: Vec<ImportId> = (0..modules.len() as u32).map(ImportId)
            .filter(|&import| is_used(uses, import) && !modules[import.index()].dynamic_import)
            .collect();
        list.extend(self.registered_modules.iter().copied().filter(|&import| {
            let module = &modules[import.index()];
            (module.dynamic_import || !is_used(uses, import)) && effect(module)
        }));
        // Stable: the first entry of a module stays the first.
        list.sort_by(|a, b| modules[a.index()].sort_cmp(&modules[b.index()]));
        // `Some(value)` names this module without a reference
        // (js_fold_basic.ml:44).
        if self.arena.js_scope.as_ref().expect("lowering scope").wrapped_options > 0 {
            let option = crate::lambda::lam_compile::runtime_module_id("Primitive_option");
            if let Err(at) = list.binary_search_by(|import| modules[import.index()].sort_cmp(&option)) {
                list.insert(at, self.add_import_module(option));
            }
        }
        let modules = &self.arena.pools.j_modules;
        let is_same = |a: ImportId, b: ImportId| {
            let (a, b) = (&modules[a.index()], &modules[b.index()]);
            a.sort_cmp(b) == Ordering::Equal
                || (!matches!(a.kind, crate::js_ir::Kind::External { .. }) && !matches!(b.kind, crate::js_ir::Kind::External { .. })
                    && a.id == b.id
                    && resolver.is_none_or(|resolver| resolver.resolve_module_path(a) == resolver.resolve_module_path(b)))
        };
        let scope = self.arena.js_scope.as_mut().expect("lowering scope");
        let has_option = scope.wrapped_options > 0;
        let is_referenced = |import: ImportId| {
            let module = &modules[import.index()];
            !module.dynamic_import
                && (is_used(&scope.import_uses, import)
                    || has_option && matches!(module.kind, crate::js_ir::Kind::Runtime) && module.id.name() == "Primitive_option")
        };
        let shared = &mut self.import_storage.shared;
        shared.clear();
        let printed = &mut scope.printed_import;
        printed.clear();
        printed.extend((0..modules.len() as u32).map(ImportId));
        list.dedup_by(|import, first| {
            let same = is_same(*import, *first);
            if same {
                // The source's entry is sorted first; when the program refers
                // to the other, the first reference decides
                // (`State::keep_first_named`).
                if modules[import.index()].kind != modules[first.index()].kind && is_referenced(*import) {
                    shared.push([*first, *import]);
                }
                printed[import.index()] = *first;
            }
            same
        });
        list
    }

    /// The names of the finished unit whose root block is `root`
    /// (`names::replay`, after `shake::shake`): the variables' in the
    /// arena's `Vars::printed`, the modules' and the cached bounds in
    /// `printed`; what the replay did. The imports it names in the program are
    /// those of `modules` that are neither dynamic nor unresolved. The replay's
    /// storage is the
    /// state's (`names::Storage`), sized by `State::finish` once per
    /// unit (`names::Storage::reserve`). Cost: one step per import, and
    /// `names::replay`.
    fn replay_names(&mut self, root: &mut B::S, modules: &[crate::bir::ImportId], printed: &mut crate::emit::Printed) -> names::Replayed {
        let mut storage = std::mem::take(&mut self.names);
        let all = &self.arena.pools.j_modules;
        storage.imports.clear();
        storage.imports.extend(modules.iter().copied().filter(|import| {
            let module = &all[import.index()];
            !module.dynamic_import && self.resolver.is_none_or(|resolver| resolver.resolve_module_path(module).is_some())
        }));
        // The replay takes the pools mutably: the raw names are taken out
        // of the scope for the call and put back.
        let mut scope = self.arena.js_scope.take().expect("lowering scope");
        scope.globals.raw_names(&self.arena, &scope.uses, &self.idents);
        let raw = std::mem::take(&mut scope.globals.raw);
        self.arena.js_scope = Some(scope);
        let names::Storage { tables, scratch, plan, imports, shake, .. } = &mut storage;
        let program = names::Program {
            imports,
            exports: &self.exported,
            raw: &raw,
            removed: &shake.removed,
        };
        // The names of the variables are written in the arena's own
        // column (`Vars::printed`, one entry per variable, unused until
        // now): the replay borrows it and gives it back.
        printed.names = std::mem::take(&mut self.arena.vars.printed);
        let replayed = names::replay(&mut self.js, &mut self.arena, root, &self.idents, &program, (tables, scratch, plan), printed);
        self.arena.js_scope.as_mut().expect("lowering scope").globals.raw = raw;
        self.arena.vars.printed = std::mem::take(&mut printed.names);
        self.names = storage;
        replayed
    }
}

impl<B: js_stmt::JsStmt> ProbeRules for State<'_, B> {
    /// A short circuit in a return continuation whose other operand says
    /// nothing is the operand that is left (`norm::in_return`). One step for
    /// each such node, which is not entered, and O(1) for one that stays; a
    /// `Some` around a constant left operand costs a step more.
    fn source_node(&self, cx: Cx, mut node: NodeId) -> NodeId {
        if matches!(cx.cont, Cont::Effect(Tail::Return(_))) {
            while let Some((_, InReturn::Operand(operand))) = self.short_in_return(node) {
                node = operand;
            }
        }
        node
    }
    /// O(1), as `label_enter`.
    fn source_enter(&mut self, cx: Cx, node: NodeId, passed: bool) { self.label_enter(cx, node, passed); }
    /// O(arity), as `label_leave`.
    fn source_leave(&mut self, output: &Probed<B>) { self.label_leave(output); }
    type Resume = expr::Resume;
    type Js = B;
    /// K1/H12: C:1529 compile_expr and K:60 compile_constant.
    /// Cost: O(1) tag dispatch plus the selected preparer: constant occurrences, application
    /// spine/arguments, recursive binders, function parameters, or switch metadata. Extending
    /// dense tables costs their newly initialized rows; descendant lowering is scheduled, not
    /// performed twice.
    fn enter(&mut self, cx: Cx, node: NodeId) -> Result<ProbePlan<Self::Resume, B>, Unsupported> {
        let value = match self.source.view(node) {
            View::Var { var } => self.js.var(&mut self.arena, var),
            View::Global { module } => {
                let mut value = self.js.qualified(&mut self.arena, module, None);
                self.js.assume_strict(&mut self.arena, &mut value);
                return Ok(ProbePlan::Ready(self.probe_leaf(cx, value)));
            }
            View::Const { value } => self.constant(value),
            View::Apply { callee, info, .. } => {
                let args = self.source.node(node).apply_args();
                let tail = self.self_call(cx, callee);
                let call = self.application(cx, callee, args, info)?;
                self.calls[call.0 as usize].as_mut().unwrap().tail = tail;
                return Ok(ProbePlan::Children(expr::Resume::Call(call)));
            }
            View::Fun { body, header } => {
                // The body is lowered next, inside the function's scope.
                names::open(&mut self.arena);
                return Ok(ProbePlan::Children(expr::Resume::Fun { body, header, loop_: self.tail_functions.get(node.index()).copied().flatten() }));
            }
            View::Let { var, value, body } => {
                if let Some(value) = value { self.record_awaited_unit(var, value); }
                if !matches!(cx.cont, Cont::Declare(..)) && let Some(value) = value {
                    if let Some(record) = self.record_copy(var, value, body) {
                        return Ok(ProbePlan::Children(expr::Resume::Record(record)));
                    }
                }
                let kind = match self.source.node(node).aux() & 3 {
                    0 => LetKind::Strict,
                    1 => LetKind::Alias,
                    2 => LetKind::StrictOpt,
                    3 => LetKind::Variable,
                    _ => unreachable!("masked let kind"),
                };
                return Ok(ProbePlan::Children(expr::Resume::Let {
                    var,
                    kind,
                    value,
                    body,
                }));
            }
            View::Seq { first, second } => {
                return Ok(ProbePlan::Children(expr::Resume::Seq { first, second }));
            }
            View::LetRec { .. } => return Ok(ProbePlan::Children(expr::Resume::Rec(self.recursive_group(node)?))),
            View::Prim { primitive, args }
                if matches!(
                    self.arena.primitive(primitive).primitive,
                    crate::lambda::lam_primitive::Primitive::Psequand
                        | crate::lambda::lam_primitive::Primitive::Psequor
                ) =>
            {
                use crate::lambda::lam_primitive::Primitive;
                let kind = match self.arena.primitive(primitive).primitive {
                    Primitive::Psequand => cond::Kind::And,
                    _ => cond::Kind::Or,
                };
                let &[left, right] = args else {
                    unreachable!("a short circuit has two operands")
                };
                if matches!(cx.cont, Cont::Effect(Tail::Return(_)))
                    && let Some((and, InReturn::Default)) = self.short_in_return(node)
                {
                    if self.drops_labels() {
                        let loops = self.loops.len() as u32;
                        return Ok(ProbePlan::Children(expr::Resume::Dropped { operand: right, value: !and, loops }));
                    }
                    let value = self.js.boolean(&mut self.arena, !and);
                    return Ok(ProbePlan::Ready(self.probe_leaf(cx, value)));
                }
                let conditional = self.conditional(cx, kind, left, right, right)?;
                return Ok(ProbePlan::Children(expr::Resume::If(conditional)));
            }
            View::Prim { primitive, .. } => {
                use crate::lambda::lam_primitive::Primitive;
                if matches!(self.arena.primitive(primitive).primitive,
                    Primitive::Pfield(_, crate::lambda::FieldDbgInfo::Module { name }) if name.as_str() == "make") {
                    if let Some(value) = self.flat_make_field(node) {
                        return Ok(ProbePlan::Ready(self.probe_bare(cx, value)));
                    }
                }
                return Ok(ProbePlan::Children(expr::Resume::Prim(prim::Prim {
                    primitive, operands: self.source.node(node).primitive_arguments(),
                })));
            }
            View::If { condition, then_, else_ } => {
                let conditional = self.conditional(cx, cond::Kind::If, condition, then_, else_)?;
                return Ok(ProbePlan::Children(expr::Resume::If(conditional)));
            }
            View::Switch { scrutinee, header, .. } => {
                let operands = self.source.node(node).switch_actions();
                if matches!(self.arena.switch(header).dispatch, crate::lambda::SwitchDispatch::Variant(_)) {
                    if variant::is_untagged(&self.arena.switch(header)) {
                        return Ok(ProbePlan::Children(expr::Resume::Untagged(self.untagged_switch(cx, scrutinee, operands, header)?)));
                    }
                    return Ok(ProbePlan::Children(expr::Resume::Variant(self.named_variant(cx, scrutinee, operands, header)?)));
                }
                return Ok(ProbePlan::Children(expr::Resume::Switch(self.integer_switch(cx, scrutinee, operands, header)?)));
            }
            View::StrSwitch { scrutinee, header, .. } => {
                let operands = self.source.node(node).switch_actions();
                return Ok(ProbePlan::Children(expr::Resume::Switch(self.string_switch(cx, scrutinee, operands, header)?)));
            }
            View::Catch { .. } => {
                return Ok(ProbePlan::Children(expr::Resume::Catch(self.catch(cx, node))));
            }
            View::Exit { label, .. } => {
                let args = self.source.node(node).exit_arguments();
                return Ok(ProbePlan::Children(expr::Resume::Exit(self.exit(label, args))));
            }
            View::Try { body, exception, handler } => return Ok(ProbePlan::Children(expr::Resume::Try(self.try_statement(cx, body, Some(exception), Some(handler), None)))),
            View::TryFinally { body, finaliser } => return Ok(ProbePlan::Children(expr::Resume::Try(self.compile_try_finally(cx, body, finaliser)))),
            View::While { .. } | View::For { .. } | View::ForOf { .. } | View::ForAwaitOf { .. } => return Ok(ProbePlan::Children(expr::Resume::Loop(self.loop_statement(cx, node)))),
            View::Break => return Ok(ProbePlan::Ready(self.loop_jump(cx, false)?)),
            View::Continue => return Ok(ProbePlan::Ready(self.loop_jump(cx, true)?)),
            View::Assign { var, value } => return Ok(ProbePlan::Children(expr::Resume::Assign { var, value })),
            View::JBin { .. }
            | View::JNot { .. }
            | View::JBnot { .. }
            | View::JTypeof { .. }
            | View::JIn { .. }
            | View::JCond { .. }
            | View::JSeq { .. }
            | View::JCall { .. }
            | View::JFlatCall { .. }
            | View::JNew { .. }
            | View::JIndex { .. }
            | View::JDot { .. }
            | View::JLength { .. }
            | View::JIsNullish { .. }
            | View::JStrAppend { .. }
            | View::JFun { .. }
            | View::JObject { .. }
            | View::JArray { .. }
            | View::JBlockLit { .. }
            | View::JOptional { .. }
            | View::JJsx { .. }
            | View::JTemplate { .. }
            | View::JTagged { .. }
            | View::JRaw { .. }
            | View::JAwait { .. }
            | View::JSpread { .. }
            | View::JQualified { .. }
            | View::JNumber { .. }
            | View::JStr { .. }
            | View::JBool
            | View::JNull
            | View::JUndefined
            | View::JJson { .. }
            | View::JRecordRest { .. }
            | View::SBlock { .. }
            | View::SDecl { .. }
            | View::SExp { .. }
            | View::SIf { .. }
            | View::SWhile { .. }
            | View::SForRangeExisting { .. }
            | View::SForRange { .. }
            | View::SForOf { .. }
            | View::SForAwaitOf { .. }
            | View::SSwitch { .. }
            | View::SReturn { .. }
            | View::SThrow { .. }
            | View::STry { .. }
            | View::SBreak { .. }
            | View::SContinue { .. }
            | View::SDebugger
            | View::SRest { .. } => unreachable!("expected level-L source"),
        };
        Ok(ProbePlan::Ready(self.probe_bare(cx, value)))
    }
    /// K4/K2/K10: C:2411 compile_let_binding_output / C:4603 compile_effect_output / C:1997 with_function_scope.
    fn children(&self, cx: Cx, resume: &Self::Resume, into: &mut Vec<(Cx, NodeId)>) {
        self.expression_children(cx, resume, into);
    }
    /// V: compile_string_switch_inner. O(1), after the scrutinee allocates
    /// its temporaries and the switch result obtains its identity.
    fn child_context(&self, cx: Cx, resume: &Self::Resume, index: usize) -> Cx {
        if let expr::Resume::Switch(frame) = resume {
            self.switch_child_context(cx, *frame, index)
        } else { cx }
    }
    /// K4/K2: C:2411 compile_let_binding_output / C:4603 compile_effect_output.
    /// Cost: that of `expression_child`: O(1) a call, plus the child
    /// function it dispatches to, the `realize` of the child and J-M14
    /// over a dropped `debugger` value.
    fn child(&mut self, cx: Cx, resume: &Self::Resume, index: usize, output: Probed<B>) -> Probed<B> {
        self.expression_child(cx, resume, index, output)
    }
    /// K0/K2/K10: C:119 append / C:4715 append_effect_output / C:562 function_expr.
    /// Cost: O(1) dispatch on the resume kind, plus the finisher it selects
    /// (`finish_primitive`, `finish_record` or `finish_expression`).
    fn finish(
        &mut self,
        cx: Cx,
        resume: Self::Resume,
        children: impl Iterator<Item = Probed<B>>,
    ) -> Result<Probed<B>, Unsupported> {
        match resume {
            expr::Resume::Prim(prim) => self.finish_primitive(cx, prim, children),
            expr::Resume::Record(record) => Ok(self.finish_record(cx, record, children)),
            resume => Ok(self.finish_expression(cx, resume, children)),
        }
    }
}

impl<B: js_stmt::JsStmt> Realizer<B> for State<'_, B> {
    /// K4/K5/K6: C:6648 declare_compiled, C:6667 assign_compiled, C:6658 return_compiled.
    /// O(1): at most one statement built and pushed.
    ///
    /// A store used for its effect is the bare assignment, which keeps the
    /// location (compiler/core/lam_compile_primitive.ml:30-36
    /// ensure_value_unit); used as a value it is a pair, whose location is
    /// dropped with the unit.
    fn leaf(&mut self, cx: Cx, mut value: B::E) -> Out<B> {
        if matches!(cx.cont, Cont::Effect(Tail::No)) {
            self.js.effect_value(&mut self.arena, &mut value);
        }
        let start = self.statements.mark();
        let mut finished = Finished::False;
        let value = match cx.cont {
            Cont::Value(Tail::No) | Cont::Value(Tail::Return(_)) | Cont::Effect(Tail::No) => {
                Some(value)
            }
            Cont::Declare(kind, var) => {
                let stmt = self.js.declare(&mut self.arena, kind, var, Some(value));
                self.statements.push(stmt);
                None
            }
            Cont::Assign(var) => {
                let stmt = self.js.assign(&mut self.arena, var, value);
                self.statements.push(stmt);
                None
            }
            Cont::Effect(Tail::Return(_)) => {
                let stmt = self.js.return_(&mut self.arena, value);
                self.statements.push(stmt);
                finished = Finished::True;
                None
            }
        };
        Out {
            stmts: self.statements.since(start),
            value,
            finished,
        }
    }
    /// js_output.ml:42 `output_of_expression ~no_effects:no_effects_const`:
    /// `dummy` where the value is used for its effect, else [`Self::leaf`].
    /// Cost: that of `leaf`, or the release of the value.
    fn bare(&mut self, cx: Cx, value: B::E) -> Out<B> {
        if !matches!(cx.cont, Cont::Effect(Tail::No)) {
            return self.leaf(cx, value);
        }
        self.js.release(&mut self.arena, value);
        Out { stmts: self.statements.mark(), value: None, finished: Finished::Dummy }
    }
    /// K2: C:4715 append_effect_output, where the value is kept and neither
    /// part has statements: a comma, the tail alone when the head has no
    /// effect, or the head alone when the tail has no value
    /// (compiler/core/js_output.ml:122). Cost: O(1), plus one step per node
    /// released.
    fn seq(&mut self, _: Cx, first: B::E, mut second: Out<B>) -> Out<B> {
        let Some(value) = second.value.take() else {
            return Out { value: Some(first), finished: Finished::False, ..second };
        };
        second.value = Some(if self.js.has(&self.arena, B::of(&first), row::flag::STRICT) {
            self.js.release(&mut self.arena, first);
            value
        } else {
            self.js.seq_rule(&mut self.arena, first, value)
        });
        second
    }
    /// The slot for the head of a sequence whose tail may push statements.
    /// O(1).
    fn hold(&mut self) -> u32 {
        self.statements.reserve()
    }
    /// compiler/core/js_output.ml:117-138 append_output of a value and the
    /// output of its tail. The head is a statement in `slot` when the tail is
    /// one, also an empty block, which leaves nothing of a head without
    /// effect. Else it is a comma with the tail's value, or the value itself.
    /// O(1), plus the scan of a tail without statements.
    fn effect_seq(&mut self, cx: Cx, slot: u32, first: B::E, second: Out<B>) -> Out<B> {
        let run = self.statements.since(Span { start: slot, len: 0 });
        if self.statements.has_statements(run) {
            self.hold_effect(slot, first);
            return Out { stmts: run, ..second };
        }
        if second.value.is_none() && second.finished == Finished::False {
            if !self.js.has(&self.arena, B::of(&first), row::flag::STRICT) {
                self.hold_effect(slot, first);
                return Out { stmts: run, ..second };
            }
            self.js.release(&mut self.arena, first);
            self.statements.remove_empty(run);
            return Out { stmts: self.statements.mark(), value: None, finished: Finished::Empty };
        }
        self.statements.remove_empty(run);
        let stmts = self.statements.mark();
        self.seq(cx, first, Out { stmts, ..second })
    }
    /// compiler/core/js_output.ml:117-138 append_output of `[Block []]` and
    /// `second`: `dummy` leaves the block, everything else opens it. O(1),
    /// plus the scan of an output without statements.
    fn after_block(&mut self, second: Out<B>) -> Out<B> {
        if second.value.is_some() || self.statements.has_statements(second.stmts) {
            return second;
        }
        let finished = match second.finished {
            Finished::True => Finished::True,
            Finished::Dummy => Finished::False,
            Finished::False | Finished::Empty => Finished::Empty,
        };
        Out { finished, ..second }
    }
    /// The head of a deferred sequence as a statement. O(1).
    fn effect(&mut self, first: B::E) -> Span {
        let mark = self.statements.mark();
        self.push_effect_value(first);
        self.statements.since(mark)
    }
    /// R1–R5: realize a deferred conditional from its value operands.
    /// Cost: that of `realize_conditional`: O(1), plus `free_effect` and
    /// `effect_output` in an effect continuation.
    fn cond(&mut self, cx: Cx, test: B::E, yes: Out<B>, no: Out<B>) -> Out<B> {
        self.realize_conditional(cx, test, yes, no)
    }
}

/// Cost: O(path segments and emitted bytes), reusing the destination.
pub(crate) fn flat_export_name_into<'a>(path: impl Iterator<Item = &'a str>, out: &mut String) {
    for (i, part) in path.enumerate() {
        if i != 0 { out.push('$'); }
        let part = if part.len() >= 3 && part.starts_with("\\\"") && part.ends_with('"') {
            &part[2..part.len() - 1]
        } else {
            part
        };
        out.push_str(part);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::size_of;

    #[test]
    fn context_sizes() {
        assert_eq!(size_of::<LoopRef>(), 4);
        assert_eq!(size_of::<JumpTop>(), 4);
        assert_eq!(size_of::<LoopTop>(), 4);
        assert_eq!(size_of::<Ret>(), 12);
        assert_eq!(size_of::<Tail>(), 12);
        assert_eq!(size_of::<Cont>(), 16);
        assert_eq!(size_of::<Cx>(), 32);
    }

    #[test]
    fn five_contexts_start_at_control_boundaries() {
        let var = VarId(0);
        let contexts = [
            Cx::value(),
            Cx::effect(),
            Cx::declare(LetKind::Strict, var),
            Cx::assign(var),
            Cx::returning(),
        ];
        for cx in contexts {
            assert_eq!(cx.jumps, JumpTop(0));
            assert_eq!(cx.loops, LoopTop(0));
            assert_eq!(cx.switch_depth, 0);
            assert!(!cx.probing);
        }
    }
    #[test]
    fn source_probe_visits_ten_thousand_nested_nodes_once() {
        struct Rules<'a> {
            source: &'a super::super::Bir,
            seen: Vec<u8>,
        }
        impl ProbeRules for Rules<'_> {
            type Resume = (NodeId, NodeId);
            type Js = crate::bir::j::rows::Rows;
            fn enter(
                &mut self,
                _: Cx,
                node: NodeId,
            ) -> Result<ProbePlan<Self::Resume, Self::Js>, super::super::bridge::Unsupported> {
                self.seen[node.index()] += 1;
                match self.source.view(node) {
                    super::super::View::Seq { first, second } => {
                        Ok(ProbePlan::Children((first, second)))
                    }
                    super::super::View::Const { .. } => Ok(ProbePlan::Ready(Probed::Out(Out {
                        stmts: Span::default(),
                        value: Some(crate::bir::j::rows::Rows::from_node(node)),
                        finished: Finished::False,
                    }))),
                    other => panic!("unexpected test source: {other:?}"),
                }
            }
            fn children(
                &self,
                cx: Cx,
                &(first, second): &Self::Resume,
                into: &mut Vec<(Cx, NodeId)>,
            ) {
                into.extend([(cx, first), (cx, second)]);
            }
            fn finish(
                &mut self,
                _: Cx,
                _: Self::Resume,
                mut children: impl Iterator<Item = Probed<crate::bir::j::rows::Rows>>,
            ) -> Result<Probed<crate::bir::j::rows::Rows>, super::super::bridge::Unsupported> {
                assert!(children.next().is_some());
                Ok(children.next().unwrap())
            }
        }
        for first_position in [false, true] {
            let mut source = super::super::Bir::default();
            source.begin_bulk();
            let constant = source.intern_const(super::super::Constant::Null);
            let mut root = source.new_node(super::super::View::Const { value: constant }, 0);
            for _ in 0..10_000 {
                let leaf = source.new_node(super::super::View::Const { value: constant }, 0);
                let (first, second) = if first_position {
                    (root, leaf)
                } else {
                    (leaf, root)
                };
                root = source.new_node(super::super::View::Seq { first, second }, 0);
            }
            source.finish_bulk(root);
            let mut rules = Rules {
                source: &source,
                seen: vec![0; source.nodes.len()],
            };
            let mut probe = SourceProbe::default();
            probe.probe(&mut rules, Cx::value(), root).unwrap();
            assert_eq!(probe.steps, 20_001);
            assert!(rules.seen.iter().all(|&visits| visits == 1));
        }
        assert_eq!(std::mem::size_of::<SourceProbe<(), crate::bir::j::rows::Rows>>(), 80);
        assert_eq!(std::mem::size_of::<ProbePlan<(), crate::bir::j::rows::Rows>>(), 20);
    }
}
