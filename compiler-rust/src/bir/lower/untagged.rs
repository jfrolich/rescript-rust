//! V: compile_untagged_switch / emit_untagged_tree / emit_untagged_clause.
//! The existing untagged_dispatch planner is unchanged. Its tree becomes an
//! explicit emission program which pauses only to lower a source body once.
use super::*;
use super::js::{Found, Pools};
use super::scope::VarFacts;
use crate::emit::row;
use crate::bir::{CaseKey, ClauseMeta, FuncId};
use crate::bir::untagged_plan::{self as dispatch, Clause, StoredTest as Test, TestId, Tree, TreeId};
use crate::lambda::{SwitchCaseTag, SwitchDispatch, SwitchKey};
use crate::types::VariantConstructorCase as Case;
use smallvec::SmallVec;

#[derive(Clone, Copy)]
pub(super) struct Untagged(pub u32);

#[derive(Clone, Copy)]
enum Op {
    Begin,
    /// An action, by its index, and whether it stands as the default here.
    Run(u32, bool),
    Cached(u32, bool),
    Empty,
    If(TestId),
    Block,
    Switch(TreeId),
}
#[derive(Clone, Copy)]
enum Work {
    Visit(TreeId, u32),
    Clause(TreeId, u32),
    Emit(Op),
}
#[derive(Clone, Copy)]
struct Action {
    source: NodeId,
    depth: u32,
    uses: u32,
    /// How many of the uses are the default.
    defaults: u32,
}
#[derive(Clone, Copy)]
struct Output {
    run: Span,
    action: u32,
    /// The action stands as the default.
    shared: bool,
    finished: Finished,
}
const NONE: u32 = u32::MAX;

/// A typed run of a pool, including a bound for its local stack operations.
#[derive(Clone, Copy)]
struct Run<T> {
    start: u32,
    len: u32,
    limit: u32,
    marker: std::marker::PhantomData<T>,
}
impl<T> Run<T> {
    /// O(1): form a checked pool run.
    /// Cost: O(1): checks/converts two span endpoints and creates a typed marker; no elements
    /// are visited.
    fn new(start: usize, len: usize, limit: usize) -> Self {
        u32::try_from(start.checked_add(limit).unwrap()).expect("untagged pool capacity");
        assert!(len <= limit);
        Self {
            start: u32::try_from(start).unwrap(),
            len: u32::try_from(len).unwrap(),
            limit: u32::try_from(limit).unwrap(),
            marker: std::marker::PhantomData,
        }
    }
    /// O(1): current initialized range.
    /// Cost: O(1): computes the start/end of this initialized typed span.
    fn range(&self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
}
struct Pool<T> {
    values: Vec<T>,
}
impl<T> Default for Pool<T> {
    /// Cost: O(1): constructs an empty typed slot vector without allocating.
    fn default() -> Self {
        Self { values: Vec::new() }
    }
}
impl<T> Pool<T> {
    /// O(1): read a live slot in place, for an entry that is not copied
    /// (an `ActionState` owns its cached statement).
    fn get_ref(&self, run: &Run<T>, index: usize) -> &T {
        assert!(index < run.len as usize);
        &self.values[run.start as usize + index]
    }
    /// O(1): update a live slot.
    fn get_mut(&mut self, run: &Run<T>, index: usize) -> &mut T {
        assert!(index < run.len as usize);
        &mut self.values[run.start as usize + index]
    }
}
impl<T: Copy> Pool<T> {
    /// O(count): reserve a disjoint stack region; never shared with a child plan.
    fn stack(&mut self, count: usize, empty: T) -> Run<T> {
        let run = Run::new(self.values.len(), 0, count);
        self.values.resize(self.values.len() + count, empty);
        run
    }
    /// O(1), with no pool growth: write a slot reserved when the plan was made.
    fn push(&mut self, run: &mut Run<T>, value: T) {
        assert!(run.len < run.limit);
        self.values[(run.start + run.len) as usize] = value;
        run.len += 1;
    }
    /// O(1): consume the most recent local stack slot.
    fn pop(&self, run: &mut Run<T>) -> T {
        assert!(run.len > 0);
        run.len -= 1;
        self.values[(run.start + run.len) as usize]
    }
    /// O(1): read a live slot.
    fn get(&self, run: &Run<T>, index: usize) -> T {
        assert!(index < run.len as usize);
        self.values[run.start as usize + index]
    }
}
/// The state of one action of a plan; it owns the statement of an action
/// emitted more than once until its last emission takes it, so it is not
/// `Copy`.
struct ActionState<S> {
    cached: Option<S>,
    remaining: u32,
    finished: Finished,
}
pub(super) struct Storage<S, E> {
    program: Pool<Op>,
    actions: Pool<Action>,
    states: Pool<ActionState<S>>,
    marks: Pool<Span>,
    outputs: Pool<Output>,
    work: Vec<Work>,
    cache: Vec<[u32; 2]>,
    test_work: Vec<(TestId, bool)>,
    test_values: Vec<E>,
    copied_vars: Vec<(VarId, VarId)>,
    program_steps: usize,
    copied_outputs: usize,
    imported: Vec<Option<ImportedPlan>>,
    facts: dispatch::FactPool,
    imported_literals: Pool<(dispatch::LiteralId, u32)>,
    imported_payloads: Pool<(dispatch::Kind, u32)>,
    literals: Vec<LiteralEmission>,
    aliases: Vec<Option<u32>>,
}
impl<S, E> Default for Storage<S, E> {
    /// Empty pools and tables, written out so that `S` and `E` need no
    /// `Default`.
    /// Cost: O(1); allocates nothing.
    fn default() -> Self {
        Self {
            program: Pool::default(),
            actions: Pool::default(),
            states: Pool::default(),
            marks: Pool::default(),
            outputs: Pool::default(),
            work: Vec::new(),
            cache: Vec::new(),
            test_work: Vec::new(),
            test_values: Vec::new(),
            copied_vars: Vec::new(),
            program_steps: 0,
            copied_outputs: 0,
            imported: Vec::new(),
            facts: dispatch::FactPool::default(),
            imported_literals: Pool::default(),
            imported_payloads: Pool::default(),
            literals: Vec::new(),
            aliases: Vec::new(),
        }
    }
}

#[derive(Clone, Copy)]
struct ImportedSpan<T> {
    start: u32,
    len: u32,
    marker: std::marker::PhantomData<T>,
}
impl<T> ImportedSpan<T> {
    /// Cost: O(1): checks/converts two span endpoints and creates a typed marker; no elements
    /// are visited.
    fn new(start: usize, end: usize) -> Self {
        Self {
            start: u32::try_from(start).unwrap(),
            len: u32::try_from(end - start).unwrap(),
            marker: std::marker::PhantomData,
        }
    }
    /// Cost: O(1): computes the start/end of this initialized typed span.
    fn range(&self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
}
struct ImportedPlan {
    facts: dispatch::Facts,
    literals: ImportedSpan<(dispatch::LiteralId, u32)>,
    payloads: ImportedSpan<(dispatch::Kind, u32)>,
}
#[derive(Clone, Copy)]
enum LiteralValue {
    String(crate::bir::StrId),
    Number(crate::bir::ConstId),
    Bool(bool),
    Null,
    Undefined,
}
struct LiteralEmission {
    key: CaseKey,
    value: LiteralValue,
}

/// The storage of a unit, with its switches imported. Reserves the domains that
/// are known from them; performs no dispatch planning. Cost: O(H + K) for H
/// switch headers and K case/fact entries, and that of [`import_switches`].
pub(super) fn prepare<S, E>(arena: &mut Bir) -> (Storage<S, E>, dispatch::Plan<u32>) {
    let mut storage = Storage::default();
    let mut graph = dispatch::Plan::default();
    let (mut literals, mut payloads, mut fact_count, mut kind_count, mut variants) = (0, 0, 0, 0, 0);
    for header in &arena.pools.switches {
        if let SwitchDispatch::Variant(facts) = &header.dispatch {
            variants += 1;
            literals += header.constants as usize;
            payloads += (header.keys.len - header.constants) as usize;
            fact_count += facts.literal_tags.len();
            kind_count += facts.block_types.len();
        }
    }
    storage.imported.reserve_exact(arena.pools.switches.len());
    storage.imported_literals.values.reserve_exact(literals);
    storage.imported_payloads.values.reserve_exact(payloads);
    storage.facts.reserve(fact_count, kind_count);
    graph.reserve_groups(literals + payloads + variants);
    graph.reserve_literal_clauses(literals + fact_count);
    // Initial room for run/branch nodes and fixed kind-dispatch scaffolding.
    // These are capacities, not a rejection bound on larger expansions.
    let graph_nodes = 4 * (literals + payloads) + 16 * variants;
    graph.reserve_trees(graph_nodes);
    graph.reserve_simplification(graph_nodes);
    storage.work.reserve_exact(graph_nodes);
    storage.program.values.reserve_exact(graph_nodes);
    // An arm may have a cached action inside and outside a switch.
    let actions = 2 * (literals + payloads + variants);
    storage.actions.values.reserve_exact(actions);
    storage.states.values.reserve_exact(actions);
    let fact_literals = arena.pools.switches.iter().filter_map(|header| {
        if let SwitchDispatch::Variant(facts) = &header.dispatch { Some(facts.literal_tags.iter()) }
        else { None }
    }).flatten();
    let arm_literals = arena.pools.switch_keys.iter().filter_map(|key| {
        if let CaseKey::Lambda(SwitchKey::Constructor(Case::Constant(tag))) = key {
            Some(&tag.literal)
        } else { None }
    });
    graph.metadata.reserve_literals(fact_literals.chain(arm_literals));
    import_switches(arena, &mut storage, &mut graph);
    (storage, graph)
}

/// Metadata-only import: no grouping, planning or simplification runs here. A
/// row for each switch header `storage` has none for. Called for the unit, and
/// again after the body of another module's function was imported into it.
/// Cost: O(H + K + B log U + A log I + E) amortized: scans H new switch headers and K case/fact
/// entries, interns B spelling bytes among U texts and A ancestry entries among I instances,
/// then creates E literal-emission rows.
pub(super) fn import_switches<S, E>(arena: &mut Bir, storage: &mut Storage<S, E>, graph: &mut dispatch::Plan<u32>) {
    let mut kinds = 0;
    for i in storage.imported.len()..arena.pools.switches.len() {
        let h = arena.switch(crate::bir::SwitchId(i as u32));
        let SwitchDispatch::Variant(facts) = h.dispatch else {
            storage.imported.push(None);
            continue;
        };
        kinds += facts.block_types.len();
        let facts = storage.facts.import(&mut graph.metadata, facts);
        let literal_start = storage.imported_literals.values.len();
        let payload_start = storage.imported_payloads.values.len();
        for (i, key) in h.keys.iter().enumerate() {
            match key {
                CaseKey::Lambda(SwitchKey::Constructor(Case::Constant(tag))) => storage
                    .imported_literals
                    .values
                    .push((graph.metadata.import_literal(&tag.literal), i as u32)),
                CaseKey::Lambda(SwitchKey::Constructor(Case::Block(block))) => {
                    if let Some(kind) = block.block_type() {
                        storage
                            .imported_payloads
                            .values
                            .push((graph.metadata.import_kind(kind), i as u32));
                    }
                }
                _ => {}
            }
        }
        storage.imported.push(Some(ImportedPlan {
            facts,
            literals: ImportedSpan::new(literal_start, storage.imported_literals.values.len()),
            payloads: ImportedSpan::new(payload_start, storage.imported_payloads.values.len()),
        }));
    }
    // Reserve inherited output text storage from the imported spellings and
    // typeof kinds before interning emission keys. No per-literal table growth.
    let new_literals = storage.literals.len()..graph.metadata.literal_count();
    let (mut strings, mut bytes) = (kinds, 8 * kinds);
    for i in new_literals.clone() {
        use dispatch::Literal as L;
        match graph.metadata.literal(dispatch::LiteralId(i as u32)) {
            L::String(s) | L::Float(s) => {
                strings += 1;
                bytes += graph.metadata.text(s).len();
            }
            L::BigInt(s) => {
                strings += 2;
                bytes += 2 * graph.metadata.text(s).len() + 1;
            }
            L::Int(_) | L::Bool(_) | L::Null | L::Undefined => {}
        }
    }
    arena.pools.strings.reserve(strings);
    arena.pools.text.reserve(bytes);
    arena.pools.text_index.reserve(strings, |&(hash, _)| hash);
    // The completed immutable metadata pool gives the exact emission-row count.
    storage.literals.reserve(new_literals.len());
    let mut bigint_spelling = String::new();
    for i in new_literals {
        use dispatch::Literal as L;
        let (key, value) = match graph.metadata.literal(dispatch::LiteralId(i as u32)) {
            L::String(s) => {
                let text = arena.intern_text(graph.metadata.text(s));
                (CaseKey::String(text), LiteralValue::String(text))
            }
            L::Float(s) => {
                let spelling = graph.metadata.text(s);
                let text = arena.intern_text(spelling);
                let value = arena.intern_float(spelling);
                (CaseKey::Float(text), LiteralValue::Number(value))
            }
            L::BigInt(s) => {
                let spelling = graph.metadata.text(s);
                let text = arena.intern_text(spelling);
                let positive = crate::types::typecore::parse_bigint_literal_into(
                    spelling,
                    &mut bigint_spelling,
                );
                bigint_spelling.insert(0, if positive { '+' } else { '-' });
                let canonical = arena.intern_text(&bigint_spelling);
                bigint_spelling.clear();
                let value = arena.intern_const(crate::bir::Constant::BigInt(canonical));
                (CaseKey::BigInt(text), LiteralValue::Number(value))
            }
            L::Int(i) => {
                let value = arena.intern_const(crate::bir::Constant::Int(i64::from(i as i32)));
                (
                    CaseKey::JavaScript(SwitchCaseTag::Int(i64::from(i as i32))),
                    LiteralValue::Number(value),
                )
            }
            L::Bool(b) => (
                CaseKey::JavaScript(SwitchCaseTag::Bool(b)),
                LiteralValue::Bool(b),
            ),
            L::Null => (CaseKey::JavaScript(SwitchCaseTag::Null), LiteralValue::Null),
            L::Undefined => (
                CaseKey::JavaScript(SwitchCaseTag::Undefined),
                LiteralValue::Undefined,
            ),
        };
        storage.literals.push(LiteralEmission { key, value });
    }
}

pub(super) struct Plan<S, E> {
    source: NodeId,
    operands: crate::bir::ListId,
    start: Span,
    cont: Cont,
    target: Option<VarId>,
    scrutinee: Option<E>,
    payload_only: bool,
    program: Run<Op>,
    pc: usize,
    actions: Run<Action>,
    states: Run<ActionState<S>>,
    marks: Run<Span>,
    outputs: Run<Output>,
}

impl<B: super::js_stmt::JsStmt> State<'_, B> {
    /// The switch headers that have a row in both tables of imported switches,
    /// how many of the rows are of a variant, and the literals of the variants
    /// without tags.
    #[cfg(test)]
    pub(super) fn switch_rows(&self) -> (usize, usize, usize) {
        let storage = &self.untagged_storage;
        let rows = self.named_metadata.rows();
        assert_eq!(rows, storage.imported.len());
        (rows, storage.imported.iter().flatten().count(), storage.literals.len())
    }

    /// V: compile_untagged_switch. O(planner work + its emitted plan + new
    /// fingerprint nodes). Stable source groups provide dense equality aliases;
    /// planner comparisons read those aliases without borrowing mutable state.
    /// Dispatch graph pools survive every construct; metadata is borrowed during planning.
    pub(super) fn untagged_switch(
        &mut self,
        cx: Cx,
        source: NodeId,
        operands: crate::bir::ListId,
        header: crate::bir::SwitchId,
    ) -> Result<Untagged, Unsupported> {
        self.prepare_switch_hashes();
        let source_count = self.source.lists.get(operands).len();
        let groups = self.group_switch_cases(operands, source_count, None);
        let mut aliases = std::mem::take(&mut self.untagged_storage.aliases);
        aliases.resize(source_count, None);
        aliases.fill(None);
        for group in 0..groups.heads.len {
            let mut case = self.group_indices[(groups.heads.start + group) as usize];
            loop {
                let source = self.source.lists.get(operands)[case];
                if self.switch_facts[source.index()].comparable() {
                    aliases[case] = Some(group);
                }
                case = self.group_indices[groups.next.start as usize + case];
                if case == super::switch::NONE {
                    break;
                }
            }
        }
        let mut dispatch = std::mem::take(&mut self.untagged_dispatch);
        let h = self.arena.switch(header);
        let n = h.constants as usize;
        let full = (h.consts_full, h.blocks_full);
        let payload_only = h.consts_full && n == 0;
        let fallback = h.has_default.then_some(h.keys.len() as u32);
        let imported = self.untagged_storage.imported[header.index()]
            .as_ref()
            .expect("imported dispatch");
        dispatch::append_bucketed(
            &mut dispatch,
            |a: &u32, b: &u32| {
                aliases[*a as usize].is_some() && aliases[*a as usize] == aliases[*b as usize]
            },
            |body: &u32| {
                aliases[*body as usize]
                    .map_or(source_count + *body as usize, |alias| alias as usize)
            },
            dispatch::BorrowedInput {
                facts: self.untagged_storage.facts.view(imported.facts),
                literal_arms: &self.untagged_storage.imported_literals.values
                    [imported.literals.range()],
                payload_arms: &self.untagged_storage.imported_payloads.values
                    [imported.payloads.range()],
                literals_complete: full.0,
                payloads_complete: full.1,
                fallback,
            },
        );
        let (program, actions) =
            self.untagged_program(&dispatch, operands, fallback, cx.switch_depth);
        // lam_compile.ml:983-1002: a clause that stands both outside and inside a
        // `switch` is compiled for each, so the second binds variables of its own.
        // One step per clause.
        for arm in 0..self.untagged_storage.cache.len() {
            let [outside, inside] = self.untagged_storage.cache[arm];
            if outside != NONE && inside != NONE {
                let second = actions.range().start + outside.max(inside) as usize;
                let source = self.untagged_storage.actions.values[second].source;
                self.untagged_storage.actions.values[second].source = self.copy_source(source);
            }
        }
        aliases.clear();
        self.untagged_storage.aliases = aliases;
        self.untagged_dispatch = dispatch;
        let start = self.statements.mark();
        let binding = match cx.cont {
            Cont::Value(_) => Some((LetKind::Strict, self.fresh_variable("tmp"))),
            Cont::Declare(kind, var) => Some((kind, var)),
            _ => None,
        };
        if let Some((kind, var)) = binding {
            let declaration = self.js.declare(&mut self.arena, kind, var, None);
            self.statements.push(declaration);
        }
        let frame = Untagged(self.untagged.len() as u32);
        let states = Run::new(
            self.untagged_storage.states.values.len(),
            actions.len as usize,
            actions.len as usize,
        );
        for action in &self.untagged_storage.actions.values[actions.range()] {
            self.untagged_storage.states.values.push(ActionState {
                cached: None,
                remaining: action.uses,
                finished: Finished::False,
            });
        }
        let marks = self
            .untagged_storage
            .marks
            .stack(program.len as usize, Span { start: 0, len: 0 });
        let outputs = self.untagged_storage.outputs.stack(
            program.len as usize,
            Output {
                run: Span { start: 0, len: 0 },
                action: NONE,
                shared: false,
                finished: Finished::False,
            },
        );
        self.untagged.push(Some(Plan {
            source,
            operands,
            start,
            cont: cx.cont,
            target: binding.map(|(_, v)| v),
            scrutinee: None,
            payload_only,
            program,
            pc: 0,
            actions,
            states,
            marks,
            outputs,
        }));
        Ok(frame)
    }

    /// V: emit_untagged_tree's order, including default before switch clauses.
    /// O(plan occurrences + clauses), using an explicit stack. Source actions
    /// are cached by dense arm index and the two in-switch states. An operation
    /// says whether its arm stands as the default there: OCaml compiles the
    /// default once and shares its block, and any other arm again wherever it
    /// stands, the default too when it stands for a literal no clause names
    /// (lam_compile.ml:983-1002).
    fn untagged_program(
        &mut self,
        plan: &dispatch::Plan<u32>,
        sources: crate::bir::ListId,
        fallback: Option<u32>,
        depth: u32,
    ) -> (Run<Op>, Run<Action>) {
        let sources = self.source.lists.get(sources);
        let storage = &mut self.untagged_storage;
        let program_start = storage.program.values.len();
        let action_start = storage.actions.values.len();
        let program = &mut storage.program.values;
        let actions = &mut storage.actions.values;
        let cache = &mut storage.cache;
        cache.resize(sources.len(), [NONE; 2]);
        cache.fill([NONE; 2]);
        let work = &mut storage.work;
        work.push(Work::Visit(plan.root(), depth));
        while let Some(task) = work.pop() {
            storage.program_steps += 1;
            match task {
                Work::Emit(op) => program.push(op),
                Work::Clause(tree, depth) => work.push(Work::Visit(tree, depth)),
                Work::Visit(tree, depth) => match plan.tree(tree) {
                    Tree::Run(_) | Tree::Fallback => {
                        let (arm, shared) = match plan.tree(tree) {
                            Tree::Run(arm) => (*arm, false),
                            _ => (fallback.unwrap(), true),
                        };
                        let slot = &mut cache[arm as usize][usize::from(depth > 0)];
                        if *slot == NONE {
                            *slot = (actions.len() - action_start) as u32;
                            actions.push(Action {
                                source: sources[arm as usize],
                                depth,
                                uses: 1,
                                defaults: u32::from(shared),
                            });
                            program.push(Op::Run(*slot, shared));
                        } else {
                            let action = &mut actions[action_start + *slot as usize];
                            action.uses += 1;
                            action.defaults += u32::from(shared);
                            program.push(Op::Cached(*slot, shared));
                        }
                    }
                    Tree::Skip => program.push(Op::Empty),
                    Tree::If(test, yes, no) => {
                        program.push(Op::Begin);
                        work.push(Work::Emit(Op::If(*test)));
                        work.push(Work::Visit(*no, depth));
                        work.push(Work::Visit(*yes, depth));
                    }
                    Tree::Block(inner) => {
                        program.push(Op::Begin);
                        work.push(Work::Emit(Op::Block));
                        work.push(Work::Visit(*inner, depth));
                    }
                    Tree::SwitchValue(clauses, default) => {
                        program.push(Op::Begin);
                        work.push(Work::Emit(Op::Switch(tree)));
                        for (_, clause) in plan.stored_value_clauses(*clauses).iter().rev() {
                            work.push(match clause {
                                Clause::FallsThrough(_) => Work::Emit(Op::Empty),
                                Clause::Body(body) => Work::Clause(*body, depth + 1),
                            });
                        }
                        work.push(Work::Visit(*default, depth + 1));
                    }
                    Tree::SwitchTypeof(clauses, default) => {
                        let cases = plan.stored_typeof_clauses(*clauses);
                        let small = cases.len() == 1 && matches!(cases[0].1, Clause::Body(_));
                        program.push(Op::Begin);
                        work.push(Work::Emit(Op::Switch(tree)));
                        if small {
                            work.push(Work::Visit(*default, depth));
                            let Clause::Body(body) = cases[0].1 else {
                                unreachable!()
                            };
                            work.push(Work::Clause(body, depth));
                        } else {
                            for (_, clause) in cases.iter().rev() {
                                work.push(match clause {
                                    Clause::FallsThrough(_) => Work::Emit(Op::Empty),
                                    Clause::Body(body) => Work::Clause(*body, depth + 1),
                                });
                            }
                            work.push(Work::Visit(*default, depth + 1));
                        }
                    }
                },
            }
        }
        (
            Run::new(
                program_start,
                program.len() - program_start,
                program.len() - program_start,
            ),
            Run::new(
                action_start,
                actions.len() - action_start,
                actions.len() - action_start,
            ),
        )
    }

    /// Schedule the scrutinee, then each first body occurrence. O(actions).
    pub(super) fn untagged_children(&self, cx: Cx, frame: Untagged, into: &mut Vec<(Cx, NodeId)>) {
        let p = self.untagged[frame.0 as usize].as_ref().unwrap();
        into.push((
            Cx {
                cont: Cont::Value(Tail::No),
                ..cx
            },
            p.source,
        ));
        let cont = p.target.map_or(cx.cont, Cont::Assign);
        into.extend(
            self.untagged_storage.actions.values[p.actions.range()]
                .iter()
                .map(|a| {
                    (
                        Cx {
                            cont,
                            switch_depth: a.depth,
                            ..cx
                        },
                        a.source,
                    )
                }),
        );
    }

    /// V: untagged_output_block. O(statements), copied into cache storage only
    /// if the plan emits the action more than once; single-use runs stay put.
    pub(super) fn untagged_child(
        &mut self,
        cx: Cx,
        frame: Untagged,
        index: usize,
        child: Probed<B>,
    ) -> Probed<B> {
        let mut p = self.untagged[frame.0 as usize].take().unwrap();
        let mut out = self.realize(cx, child);
        if index == 0 {
            let mut value = out.value.unwrap();
            if !p.payload_only && !matches!(self.js.kind(&self.arena, B::of(&value)), row::Kind::Var | row::Kind::Qualified) {
                let var = self.fresh_variable("tmp");
                let declaration = self.js.declare(&mut self.arena, LetKind::Strict, var, Some(value));
                self.statements.push(declaration);
                value = self.js.var(&mut self.arena, var);
            }
            p.scrutinee = Some(value);
        } else {
            let Op::Run(action, shared) = self.untagged_storage.program.get(&p.program, p.pc) else {
                unreachable!("paused for source action")
            };
            assert_eq!(action as usize, index - 1);
            p.pc += 1;
            if let Some(value) = out.value.take() {
                self.push_effect_value(value);
            }
            self.unnest(out.stmts.start);
            out.stmts = self.statements.since(Span {
                start: out.stmts.start,
                len: 0,
            });
            let source = self.untagged_storage.actions.get(&p.actions, action as usize).source;
            self.locate_switch_run(source, out.stmts);
            self.untagged_storage
                .states
                .get_mut(&p.states, action as usize)
                .finished = out.finished;
            if self
                .untagged_storage
                .actions
                .get(&p.actions, action as usize)
                .uses
                > 1
            {
                let list = self.statements.take_list(&mut self.js, &mut self.arena, out.stmts);
                self.untagged_storage
                    .states
                    .get_mut(&p.states, action as usize)
                    .cached = Some(self.js.block_of(&mut self.arena, list));
                self.emit_cached_action(&mut p, action, shared);
            } else {
                self.untagged_storage
                    .states
                    .get_mut(&p.states, action as usize)
                    .remaining -= 1;
                self.untagged_storage.outputs.push(
                    &mut p.outputs,
                    Output {
                        run: out.stmts,
                        action,
                        shared,
                        finished: out.finished,
                    },
                );
            }
        }
        let dispatch = std::mem::take(&mut self.untagged_dispatch);
        self.advance_untagged(&mut p, &dispatch);
        self.untagged_dispatch = dispatch;
        self.untagged[frame.0 as usize] = Some(p);
        Probed::Out(Out {
            stmts: self.statements.mark(),
            value: None,
            finished: Finished::False,
        })
    }

    /// Copy the cached statement of `action`, a multiply-emitted one, in
    /// place; never relower its source. O(emitted nodes): one step per node
    /// `copy_stmt` copies, plus `name_fresh`.
    fn copy_dispatch_output(&mut self, p: &Plan<B::S, B::E>, action: usize, shared: bool) -> B::S {
        self.copy_named(shared, |state, vars| {
            let cached = state.untagged_storage.states.get_ref(&p.states, action).cached.as_ref();
            state.js.copy_stmt(&mut state.arena, cached.expect("cached action"), vars)
        })
    }

    /// A copy made by `copy` with the reused vector of the binders it
    /// freshens, which are then named (`name_fresh`, `shared`) and the vector given
    /// back; counts one copied output. Cost: what `copy` costs, plus
    /// `name_fresh`'s O(fresh binders); allocates nothing once the vector
    /// has its capacity.
    fn copy_named<R>(&mut self, shared: bool, copy: impl FnOnce(&mut Self, &mut Vec<(VarId, VarId)>) -> R) -> R {
        self.untagged_storage.copied_outputs += 1;
        let mut vars = std::mem::take(&mut self.untagged_storage.copied_vars);
        let copied = copy(self, &mut vars);
        self.name_fresh(&mut vars, shared);
        self.untagged_storage.copied_vars = vars;
        copied
    }

    /// Name each binder a copy freshened, and drain `vars`. One of the source
    /// gets the identifier, order and origin of what it was copied from: both
    /// copies print one name, and a function called once in each is called
    /// twice, as in the pass, where they share the identifier. So does one the
    /// lowering made (`tmp`) when the pass shares the block, `shared`; else the
    /// pass has compiled the clause again and made another. O(fresh binders); no
    /// allocation once `idents` has its capacity.
    pub(super) fn name_fresh(&mut self, vars: &mut Vec<(VarId, VarId)>, shared: bool) {
        for (new, old) in vars.drain(..) {
            assert_eq!(new.index(), self.idents.len());
            let origin = self.arena.vars.j_origin[old.index()];
            if shared || origin.0 < self.source_variables {
                self.idents.push(self.idents[old.index()]);
                self.arena.vars.order[new.index()] = self.arena.vars.order(old);
                self.arena.vars.j_origin[new.index()] = origin;
            } else {
                let order = self.next_order;
                self.next_order = order.checked_add(1).expect("identifier order capacity");
                let name = self.idents[old.index()].name_atom();
                self.idents.push(Ident::new(name, order as i32, crate::ident::IdentFlags::NONE));
                self.arena.vars.order[new.index()] = order;
            }
        }
    }

    /// V: untagged_fallback_block, generalized to all shared plan actions.
    /// O(output size) for repeated occurrences; the last takes the original. Where
    /// the action stands as the default, `shared`, more than once, the names of the
    /// original are those of the default: the last then takes it only if it is one,
    /// else a copy as the others do, and the original is released.
    fn emit_cached_action(&mut self, p: &mut Plan<B::S, B::E>, action: u32, shared: bool) {
        let i = action as usize;
        let named = self.untagged_storage.actions.get(&p.actions, i).defaults > 1;
        self.untagged_storage.states.get_mut(&p.states, i).remaining -= 1;
        let last = self.untagged_storage.states.get_ref(&p.states, i).remaining == 0;
        let copied = (!last || named && !shared).then(|| self.copy_dispatch_output(p, i, named && shared));
        let original = if last { self.untagged_storage.states.get_mut(&p.states, i).cached.take() } else { None };
        let root = match (copied, original) {
            (Some(copied), original) => {
                if let Some(original) = original {
                    self.js.release_stmt(&mut self.arena, original);
                }
                copied
            }
            (None, original) => original.expect("cached action"),
        };
        let start = self.statements.mark();
        let statements = &mut self.statements;
        self.js.unblock(&mut self.arena, root, |s| statements.push(s));
        self.untagged_storage.outputs.push(
            &mut p.outputs,
            Output {
                run: self.statements.since(start),
                action,
                shared,
                finished: self.untagged_storage.states.get_ref(&p.states, i).finished,
            },
        );
    }

    /// A scrutinee occurrence. O(1) for variables (the normal bound case),
    /// otherwise O(emitted expression) for the legacy payload-only form: one
    /// step per node `copy_fresh` copies, plus `name_fresh`.
    fn untagged_scrutinee(&mut self, p: &Plan<B::S, B::E>) -> B::E {
        let value = p.scrutinee.as_ref().unwrap();
        if let Some(var) = self.js.var_of(&self.arena, B::of(value)) {
            self.js.var(&mut self.arena, var)
        } else {
            self.copy_named(true, |state, vars| state.js.copy_fresh(&mut state.arena, B::of(value), vars))
        }
    }

    /// V: emit_untagged_tree. O(emitted program steps + J-rule costs), with
    /// all control stacks explicit and all kept statement runs left in place.
    fn advance_untagged(&mut self, p: &mut Plan<B::S, B::E>, dispatch: &dispatch::Plan<u32>) {
        while p.pc < p.program.len as usize {
            let op = self.untagged_storage.program.get(&p.program, p.pc);
            if matches!(op, Op::Run(..)) {
                break;
            }
            p.pc += 1;
            match op {
                Op::Run(..) => unreachable!(),
                Op::Begin => {
                    let start = self.statements.mark();
                    self.statements.reserve();
                    self.untagged_storage.marks.push(&mut p.marks, start);
                }
                Op::Empty => self.untagged_storage.outputs.push(
                    &mut p.outputs,
                    Output {
                        run: self.statements.mark(),
                        action: NONE,
                        shared: false,
                        finished: Finished::False,
                    },
                ),
                Op::Cached(action, shared) => self.emit_cached_action(p, action, shared),
                Op::If(test) => {
                    let no = self.untagged_storage.outputs.pop(&mut p.outputs);
                    let yes = self.untagged_storage.outputs.pop(&mut p.outputs);
                    let test = self.untagged_test(p, dispatch, test);
                    self.untagged_if(p, test, yes.run, no.run);
                }
                Op::Block => {
                    let out = self.untagged_storage.outputs.pop(&mut p.outputs);
                    let start = self.untagged_storage.marks.pop(&mut p.marks);
                    let only = self.unnest(out.run.start);
                    let run = self.statements.since(Span {
                        start: out.run.start,
                        len: 0,
                    });
                    let block = if let Some(slot) = only {
                        let statement = self.statements.take(slot);
                        self.statements.kill(run);
                        statement
                    } else {
                        let list = self.statements.take_list(&mut self.js, &mut self.arena, run);
                        self.js.explicit_block(&mut self.arena, list)
                    };
                    self.place(start.start, block);
                    self.untagged_storage.outputs.push(
                        &mut p.outputs,
                        Output {
                            run: self.statements.since(start),
                            action: NONE,
                            shared: false,
                            finished: Finished::False,
                        },
                    );
                }
                Op::Switch(tree) => self.untagged_switch_statement(p, dispatch, tree),
            }
        }
    }

    /// V: untagged_if. One `S.if_` statement whatever the continuation, as
    /// `compile_untagged_plan` gives it (compiler/core/lam_compile.ml:1008,
    /// 1028). When the rule turns the `if` into a guard and a sequence,
    /// that block stays one statement, also where the dispatch returns: an
    /// enclosing `if` then does not see the sequence's last `return` and
    /// keeps its `else`. O(statements consumed by J-S3).
    fn untagged_if(&mut self, p: &mut Plan<B::S, B::E>, test: B::E, yes: Span, no: Span) {
        let start = self.untagged_storage.marks.pop(&mut p.marks);
        let statement = self.if_statement(test, yes, no);
        self.place(start.start, statement);
        self.untagged_storage.outputs.push(
            &mut p.outputs,
            Output {
                run: self.statements.since(start),
                action: NONE,
                shared: false,
                finished: Finished::False,
            },
        );
    }

    /// V: emit_untagged_clause. O(1) control/exit facts, plus one list transfer.
    /// Adds the variables that a clause of the default action declares to
    /// `declared`, when it is given: one read per statement of the clause.
    fn untagged_clause(
        &mut self,
        p: &Plan<B::S, B::E>,
        out: Output,
        declared: Option<&mut SmallVec<[VarId; 4]>>,
    ) -> (B::S, ClauseMeta) {
        let should_break = if out.action == NONE {
            false
        } else if out.shared {
            !self.statements.last(out.run).is_some_and(|s| {
                matches!(
                    self.js.stmt_kind(&self.arena, s),
                    row::Kind::Return | row::Kind::Throw | row::Kind::Continue | row::Kind::Break
                )
            })
        } else {
            out.finished != Finished::True
                && (!matches!(p.cont, Cont::Effect(Tail::Return(_)))
                    || self.switch_has_exit(
                        self.untagged_storage
                            .actions
                            .get(&p.actions, out.action as usize)
                            .source,
                    ))
        };
        let loc = if out.action != NONE && !out.shared {
            self.switch_location(
                self.untagged_storage
                    .actions
                    .get(&p.actions, out.action as usize)
                    .source,
            )
        } else {
            None
        };
        let list = self.statements.take_list(&mut self.js, &mut self.arena, out.run);
        if let Some(declared) = declared
            && out.shared
        {
            self.js.declarations(&self.arena, list, |js, a, s| declared.extend(js.declared(a, s)));
        }
        (
            self.js.block_of(&mut self.arena, list),
            ClauseMeta {
                should_break,
                comment: None,
                loc,
            },
        )
    }

    /// V: default_beside_fallback, on `list`, the default of a `switch`;
    /// `declared` are the variables another clause declares, a copy of the
    /// default action. All clauses are one scope, so a variable that both
    /// declare becomes one of its own in the default (THREE_TREES 11.4, item
    /// 16): it stops being a copy of the other (`VarTable::j_origin`), and
    /// both are marked `TWICE`. Adds to `own` what it was a copy of and the
    /// variable. O(statements of the default), and one step per pair of
    /// variables.
    fn default_beside_fallback(&mut self, list: B::L, declared: &[VarId], own: &mut SmallVec<[(VarId, VarId); 4]>) {
        let idents = &self.idents;
        self.js.declarations(&self.arena, list, |js, a, s| {
            if let Some(var) = js.declared(a, s)
                && declared.iter().any(|other| idents[other.index()] == idents[var.index()])
            {
                own.push((a.vars.j_origin[var.index()], var));
            }
        });
        for &(origin, var) in own.iter() {
            assert_ne!(origin, var, "the default is lowered before the clauses, so it holds a copy");
            let scope = self.arena.js_scope.as_mut().expect("lowering scope");
            for other in declared.iter().filter(|other| self.idents[other.index()] == self.idents[var.index()]) {
                scope.facts[other.index()].state |= VarFacts::TWICE;
            }
            scope.facts[var.index()].state = scope.facts[origin.index()].state | VarFacts::TWICE;
            let order = self.next_order;
            self.next_order = order.checked_add(1).expect("identifier order capacity");
            let name = self.idents[var.index()].name_atom();
            self.idents[var.index()] = Ident::new(name, order as i32, crate::ident::IdentFlags::NONE);
            self.arena.vars.order[var.index()] = order;
            self.arena.vars.j_origin[var.index()] = var;
        }
    }

    /// The default `body` can hold the action once more, in a block of its
    /// own. The variables there are copies of `own`'s, as OCaml's are one with
    /// those of the default. One that nothing reads is not printed and stays
    /// as it is. One step per node of `body`, function literals included, and
    /// one per variable of `own` at each reference; one list per literal.
    fn copies_deeper_in_default(&mut self, body: &B::S, own: &[(VarId, VarId)]) {
        let mut deeper = SmallVec::<[(VarId, VarId); 4]>::new();
        let mut functions = SmallVec::<[FuncId; 4]>::new();
        let mut found = |a: &Pools, functions: &mut SmallVec<[FuncId; 4]>, found| match found {
            Found::Var { var, .. } => {
                if let Some(&(_, new)) = own.iter().find(|(origin, _)| *origin == a.vars.j_origin[var.index()]) {
                    deeper.push((var, new));
                }
            }
            Found::Module { .. } => {}
            Found::Function(header) => functions.push(header),
        };
        self.js.references_in(&self.arena, body, |at| found(&self.arena, &mut functions, at));
        while let Some(header) = functions.pop() {
            let list = self.js.literal_body(&mut self.arena, header);
            let mut statements = SmallVec::<[B::S; 4]>::new();
            for index in 0..self.js.len(&self.arena, list) {
                let statement = self.js.take_at(&mut self.arena, list, index);
                self.js.references_in(&self.arena, &statement, |at| found(&self.arena, &mut functions, at));
                statements.push(statement);
            }
            let list = self.js.list(&mut self.arena, statements.len() as u32, statements.into_iter());
            self.js.set_literal_body(&mut self.arena, header, list);
        }
        for (var, new) in deeper {
            self.idents[var.index()] = self.idents[new.index()];
            self.arena.vars.order[var.index()] = self.arena.vars.order(new);
            self.arena.vars.j_origin[var.index()] = new;
            self.arena.js_scope.as_mut().expect("lowering scope").facts[var.index()].state |= VarFacts::TWICE;
        }
    }

    /// V: emit_untagged_tree's value/typeof switch arms. O(clauses + statements
    /// transferred), with default-first source order and case-first output.
    fn untagged_switch_statement(
        &mut self,
        p: &mut Plan<B::S, B::E>,
        dispatch: &dispatch::Plan<u32>,
        tree: TreeId,
    ) {
        let (cases, typeof_, value_switch) = match dispatch.tree(tree) {
            Tree::SwitchValue(clauses, _) => (*clauses, false, true),
            Tree::SwitchTypeof(clauses, _) => {
                let cases = dispatch.stored_typeof_clauses(*clauses);
                if cases.len() == 1 && matches!(cases[0].1, Clause::Body(_)) {
                    let no = self.untagged_storage.outputs.pop(&mut p.outputs);
                    let yes = self.untagged_storage.outputs.pop(&mut p.outputs);
                    let value = self.untagged_scrutinee(p);
                    let test = self.untagged_typeof(value, &cases[0].0);
                    self.untagged_if(p, test, yes.run, no.run);
                    return;
                }
                (*clauses, true, false)
            }
            _ => unreachable!("switch operation"),
        };
        let count = cases.len();
        let keys = crate::bir::KeySpan {
            start: self.arena.pools.switch_keys.len() as u32,
            len: count as u32,
        };
        let start = self.untagged_storage.marks.pop(&mut p.marks);
        let base = p.outputs.len as usize - count - 1;
        let default = self.untagged_storage.outputs.get(&p.outputs, base);
        let has_default = !value_switch || self.statements.has_statements(default.run);
        let action_count = count + usize::from(has_default);
        let mut declared = SmallVec::<[VarId; 4]>::new();
        // The clause runs are taken below while the actions are assembled,
        // so the actions go into holes reserved above them, one per action.
        let mark = self.statements.mark();
        for _ in 0..action_count {
            self.statements.reserve();
        }
        let clauses = crate::bir::ClauseSpan {
            start: self.arena.pools.switch_clauses.len() as u32,
            len: action_count as u32,
        };
        for i in 0..count {
            let key = if value_switch {
                self.untagged_storage.literals[dispatch.stored_value_clauses(cases)[i].0.0 as usize]
                    .key
                    .clone()
            } else {
                CaseKey::String(
                    self.arena
                        .intern_text(dispatch.stored_typeof_clauses(cases)[i].0.typeof_name().unwrap()),
                )
            };
            self.arena.pools.switch_keys.push(key);
            let (body, mut meta) = self.untagged_clause(
                p,
                self.untagged_storage.outputs.get(&p.outputs, base + 1 + i),
                has_default.then_some(&mut declared),
            );
            let clause = match dispatch.tree(tree) {
                Tree::SwitchValue(c, _) => &dispatch.stored_value_clauses(*c)[i].1,
                Tree::SwitchTypeof(c, _) => &dispatch.stored_typeof_clauses(*c)[i].1,
                _ => unreachable!(),
            };
            if let Clause::FallsThrough(Some(arm)) = clause {
                meta.loc = self.switch_location(self.source.lists.get(p.operands)[*arm as usize]);
            }
            self.statements.fill(mark.start + i as u32, body);
            self.arena.pools.switch_clauses.push(meta);
        }
        if has_default {
            let list = self.statements.take_list(&mut self.js, &mut self.arena, default.run);
            let mut own = SmallVec::<[(VarId, VarId); 4]>::new();
            if !declared.is_empty() {
                self.default_beside_fallback(list, &declared, &mut own);
            }
            let body = self.js.block_of(&mut self.arena, list);
            if !own.is_empty() {
                self.copies_deeper_in_default(&body, &own);
            }
            self.statements.fill(mark.start + count as u32, body);
            self.arena.pools.switch_clauses.push(ClauseMeta {
                should_break: false,
                comment: None,
                loc: None,
            });
        } else {
            self.statements.kill(default.run);
        }
        let actions = self.statements.take_list(&mut self.js, &mut self.arena, self.statements.since(mark));
        p.outputs.len = base as u32;
        let mut scrutinee = self.untagged_scrutinee(p);
        if typeof_ {
            scrutinee = self.js.typeof_plain(&mut self.arena, scrutinee);
        }
        let header = self.arena.switch_record(crate::bir::SwitchRecord {
            constants: count as u32,
            keys,
            clauses,
            consts_full: false,
            blocks_full: false,
            has_default,
            dispatch: SwitchDispatch::Direct,
        });
        let statement = self.js.switch(&mut self.arena, scrutinee, actions, header, true);
        self.statements.fill(start.start, statement);
        self.untagged_storage.outputs.push(
            &mut p.outputs,
            Output {
                run: self.statements.since(start),
                action: NONE,
                shared: false,
                finished: Finished::False,
            },
        );
    }

    /// V: untagged_typeof_expr. O(1), retaining raw typeof rather than folding.
    fn untagged_typeof(&mut self, value: B::E, kind: &dispatch::Kind) -> B::E {
        let value = self.js.typeof_plain(&mut self.arena, value);
        let text = self.js.string(&mut self.arena, kind.typeof_name().expect("typeof kind"));
        self.primitive_literal_comparison(crate::lambda::Comparison::Eq, value, text, false)
    }

    /// V: untagged_test_expr. O(test occurrences + emitted scrutinee copies),
    /// using explicit stacks instead of recursion on the planner's tests.
    fn untagged_test(&mut self, p: &Plan<B::S, B::E>, dispatch: &dispatch::Plan<u32>, test: TestId) -> B::E {
        let mut work = std::mem::take(&mut self.untagged_storage.test_work);
        let mut values = std::mem::take(&mut self.untagged_storage.test_values);
        work.push((test, false));
        while let Some((id, done)) = work.pop() {
            let test = dispatch.stored_test(id);
            if !done {
                work.push((id, true));
                match test {
                    Test::Not(a) => work.push((*a, false)),
                    Test::And(a, b) | Test::Or(a, b) => {
                        work.push((*b, false));
                        work.push((*a, false));
                    }
                    _ => {}
                }
                continue;
            }
            let value = match test {
                Test::Equals(tag) => {
                    let left = self.untagged_scrutinee(p);
                    let right = match self.untagged_storage.literals[tag.0 as usize].value {
                        LiteralValue::String(text) => self.js.str(&mut self.arena, text),
                        LiteralValue::Number(value) => self.js.number(&mut self.arena, value),
                        LiteralValue::Bool(b) => self.js.boolean(&mut self.arena, b),
                        LiteralValue::Null => self.js.null(&mut self.arena),
                        LiteralValue::Undefined => self.js.undefined(&mut self.arena, false),
                    };
                    self.primitive_literal_comparison(crate::lambda::Comparison::Eq, left, right, false)
                }
                Test::Typeof(kind) => {
                    let value = self.untagged_scrutinee(p);
                    self.untagged_typeof(value, kind)
                }
                Test::Instance(instance) => {
                    let value = self.untagged_scrutinee(p);
                    self.untagged_instance(value, &dispatch.metadata, *instance)
                }
                Test::NotNull => {
                    let value = self.untagged_scrutinee(p);
                    let null = self.js.null(&mut self.arena);
                    let eq = self.js.bin(&mut self.arena, crate::js_ir::BinOp::EqEqEq, value, null);
                    self.js.not(&mut self.arena, eq)
                }
                Test::Not(_) => {
                    let value = values.pop().unwrap();
                    self.js.not(&mut self.arena, value)
                }
                Test::And(..) | Test::Or(..) => {
                    let r = values.pop().unwrap();
                    let l = values.pop().unwrap();
                    self.js.bin(
                        &mut self.arena,
                        if matches!(test, Test::And(..)) {
                            crate::js_ir::BinOp::And
                        } else {
                            crate::js_ir::BinOp::Or
                        },
                        l,
                        r,
                    )
                }
            };
            values.push(value);
        }
        let value = values.pop().unwrap();
        self.untagged_storage.test_work = work;
        self.untagged_storage.test_values = values;
        value
    }

    /// V: is_instance_of. O(class key bytes) for a class
    /// (`class_constructor`); an array test is `Array.isArray(value)` with
    /// the same ordinary CallInfo as the legacy constructor.
    fn untagged_instance(
        &mut self,
        value: B::E,
        metadata: &dispatch::Metadata,
        instance: dispatch::InstanceId,
    ) -> B::E {
        if metadata.is_class(instance) {
            let class = self.class_constructor(metadata.instance_name(instance));
            return self.js.bin(&mut self.arena, crate::js_ir::BinOp::InstanceOf, value, class);
        }
        let var = self.arena.new_var_id(crate::name::Name::new("Array"), 0);
        self.idents.push(Ident::create_persistent("Array"));
        self.arena.vars.flags[var.index()].0 |=
            crate::bir::VarFlags::JS_GLOBAL | crate::bir::VarFlags::JS_IDENT;
        let array = self.js.var(&mut self.arena, var);
        let property = self.arena.intern_text("isArray");
        let callee = self.js.dot(&mut self.arena, array, property, crate::js_ir::arena::FieldPos::NONE, false);
        let info = self.arena.js_info(crate::bir::JsPayload::Call(
            crate::js_ir::CallInfo::default(),
        ));
        let mark = self.js.mark();
        self.js.push(value);
        self.js.call(&mut self.arena, callee, mark, info)
    }

    /// V:225 class_constructor: the constructor of a class, read like the
    /// value of an external (`translate_scoped_module_value`). `key` is
    /// `ClassName::to_key`: a global path, such as `Intl.Locale`, is the
    /// global of its first segment with the others as properties; for
    /// `module\0path` the first segment of the path is a member of the
    /// module's import (its default import when the segment is `default`),
    /// the others properties. Cost: O(key bytes): one split, one global or
    /// import registration (`global_value`, `external_module_parts`), one
    /// member per further segment; nothing is allocated once the tables
    /// have their capacity.
    fn class_constructor(&mut self, key: &str) -> B::E {
        let (module, path) = match key.rsplit_once('\0') {
            Some((module, path)) => (Some(module), path),
            None => (None, key),
        };
        let mut segments = path.split('.');
        let head = segments.next().expect("a class path has a name");
        let mut class = match module {
            None => self.global_value(head),
            Some(bundle) => {
                let module = self.external_module_parts(
                    bundle,
                    &crate::lambda::lam_primitive::ModuleBindName::PhintNothing,
                    None,
                    head == "default",
                    false,
                );
                let member = Some(self.arena.intern_text(head));
                self.js.qualified(&mut self.arena, module, member)
            }
        };
        for segment in segments {
            class = self.member(class, segment);
        }
        class
    }

    /// V: compile_untagged_switch result. O(trailing empty block shells),
    /// amortized by their removal; the scrutinee template is released once.
    pub(super) fn finish_untagged(&mut self, cx: Cx, frame: Untagged) -> Probed<B> {
        let p = self.untagged[frame.0 as usize].take().unwrap();
        while self.untagged.last().is_some_and(Option::is_none) {
            self.untagged.pop();
        }
        assert_eq!(p.pc, p.program.len as usize);
        assert_eq!(p.outputs.len as usize, 1);
        self.js.release(&mut self.arena, p.scrutinee.unwrap());
        // `append_output` opens an output that is one block, whatever the
        // continuation (compiler/core/js_output.ml:131-137).
        self.unnest(p.start.start);
        let value = match cx.cont {
            Cont::Value(_) => Some(self.js.var(&mut self.arena, p.target.unwrap())),
            _ => None,
        };
        Probed::Out(Out {
            stmts: self.statements.since(p.start),
            value,
            finished: Finished::False,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::{
        arena::LamArena, lam_constant::Constant as C, lam_primitive::Primitive as LambdaPrimitive,
    };
    use crate::types::{
        ShapeAllocation, VariantBlock, VariantBlockType, VariantInstance,
        VariantLiteralTag as Literal, VariantMatchingFacts, VariantTag,
    };

    #[test]
    fn untagged_forms_match_legacy() {
        let array =
            VariantBlockType::Instance(VariantInstance::Array(ShapeAllocation::TUPLE_ARRAY));
        let class = VariantBlockType::Instance(VariantInstance::Class {
            name: "Intl.Locale".into(),
            ancestors: vec![],
            blocks: crate::types::ClassBlocks::fresh(0),
        });
        let forms = [
            vec![],
            vec![VariantBlockType::Number],
            vec![VariantBlockType::String, VariantBlockType::Number],
            vec![VariantBlockType::Object, array.clone()],
            vec![VariantBlockType::Object, array.clone(), class.clone()],
            vec![
                VariantBlockType::Number,
                VariantBlockType::String,
                VariantBlockType::Bigint,
                VariantBlockType::Boolean,
                VariantBlockType::Symbol,
                VariantBlockType::Function,
                VariantBlockType::Object,
                array,
                class,
            ],
            vec![VariantBlockType::Unknown],
        ];
        for kinds in forms {
            for literals in [
                vec![],
                vec![Literal::String("single".into())],
                vec![Literal::Float("1.5".into())],
                vec![Literal::BigInt("2".into())],
                vec![
                    Literal::Null,
                    Literal::Undefined,
                    Literal::String("none".into()),
                    Literal::Bool(true),
                    Literal::Int(1),
                    Literal::Float("1.5".into()),
                    Literal::BigInt("2".into()),
                ],
            ] {
                for full in [[false, false], [true, false], [false, true], [true, true]] {
                    for fallback in [false, true] {
                        for effects in [false, true] {
                            let mut a = LamArena::new();
                            let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
                            let x = if effects {
                                a.prim_raw(
                                    LambdaPrimitive::PinitMod,
                                    &[x],
                                    crate::lambda::LamLoc::NONE,
                                )
                            } else {
                                x
                            };
                            let constants: Vec<_> = literals
                                .iter()
                                .enumerate()
                                .map(|(i, literal)| {
                                    SwitchKey::Constructor(Case::Constant(VariantTag {
                                        name: crate::name::Name::new(&format!("C{i}")),
                                        literal: literal.clone(),
                                    }))
                                })
                                .collect();
                            let blocks: Vec<_> = kinds
                                .iter()
                                .enumerate()
                                .map(|(i, kind)| {
                                    SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                                        tag: VariantTag {
                                            name: crate::name::Name::new(&format!("B{i}")),
                                            literal: Literal::String(format!("B{i}")),
                                        },
                                        block_type: kind.clone(),
                                    }))
                                })
                                .collect();
                            let mut actions = Vec::new();
                            for i in 0..constants.len() + blocks.len() + usize::from(fallback) {
                                let value = a.const_(C::Int {
                                    i: (i / 2) as i32,
                                    comment: None,
                                });
                                let body = if effects {
                                    a.prim_raw(
                                        LambdaPrimitive::PinitMod,
                                        &[value],
                                        crate::lambda::LamLoc::NONE,
                                    )
                                } else {
                                    value
                                };
                                actions.push(body);
                            }
                            let info = a.add_switch(
                                full[0],
                                constants,
                                full[1],
                                blocks,
                                fallback,
                                SwitchDispatch::Variant(VariantMatchingFacts {
                                    tag_name: None,
                                    literal_tags: literals.clone(),
                                    block_types: kinds.clone(),
                                }),
                            );
                            let actions = a.add_list(&actions);
                            let root = a.switch_raw(x, actions, info);
                            oracle_tests::compare(a, root);
                        }
                    }
                }
            }
        }
    }

    /// The class of an `@instanceOf` type read as the legacy
    /// `class_constructor` reads it: a global path, an export of a module
    /// (its default export, a scoped export) imported once per module and
    /// import kind, and a global named like an export, in one dispatch.
    #[test]
    fn classes_of_modules_and_globals_match_legacy() {
        let class = |module_: Option<&str>, path: &str| {
            VariantBlockType::Instance(VariantInstance::Class {
                name: crate::types::ClassName {
                    module_: module_.map(str::to_string),
                    path: path.to_string(),
                },
                ancestors: vec![],
                blocks: crate::types::ClassBlocks::fresh(0),
            })
        };
        let kinds = [
            class(Some("./lib.mjs"), "Circle"),
            class(Some("./lib.mjs"), "shapes.Square"),
            class(Some("./lib.mjs"), "default"),
            class(Some("three"), "Mesh"),
            class(None, "Circle"),
            class(None, "Intl.Locale"),
            VariantBlockType::String,
        ];
        let mut a = LamArena::new();
        let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
        let blocks: Vec<_> = kinds
            .iter()
            .enumerate()
            .map(|(i, kind)| {
                SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                    tag: VariantTag {
                        name: crate::name::Name::new(&format!("B{i}")),
                        literal: Literal::String(format!("B{i}")),
                    },
                    block_type: kind.clone(),
                }))
            })
            .collect();
        let actions: Vec<_> = (0..kinds.len())
            .map(|i| a.const_(C::Int { i: i as i32, comment: None }))
            .collect();
        let info = a.add_switch(
            true,
            [],
            true,
            blocks,
            false,
            SwitchDispatch::Variant(VariantMatchingFacts {
                tag_name: None,
                literal_tags: vec![],
                block_types: kinds.to_vec(),
            }),
        );
        let actions = a.add_list(&actions);
        let root = a.switch_raw(x, actions, info);
        oracle_tests::compare(a, root);
    }

    #[test]
    fn a_clause_without_statements_follows_a_clause_that_was_taken() {
        // A clause that is an exit to a catch whose handler follows its body
        // lowers to no statement, so the run of the clause before it is the
        // top of the stack when that clause is taken.
        let kinds = [VariantBlockType::Object];
        // Three literal cases and one block case; `mask` says which exit.
        // The smallest that needs it is the third literal alone (mask 4).
        for mask in 1..16u32 {
            let literals: Vec<_> = (0..3).map(|i| Literal::String(format!("l{i}"))).collect();
            let exits: Vec<_> = (0..4).map(|i| mask >> i & 1 == 1).collect();
            let mut a = LamArena::new();
            let constants: Vec<_> = literals
                .iter()
                .enumerate()
                .map(|(i, literal)| {
                    SwitchKey::Constructor(Case::Constant(VariantTag {
                        name: crate::name::Name::new(&format!("C{i}")),
                        literal: literal.clone(),
                    }))
                })
                .collect();
            let block = SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                tag: VariantTag {
                    name: crate::name::Name::new("B"),
                    literal: Literal::String("B".into()),
                },
                block_type: kinds[0].clone(),
            }));
            let effect = |a: &mut LamArena, i: i32| {
                let value = a.const_(C::Int { i, comment: None });
                a.prim_raw(
                    LambdaPrimitive::PinitMod,
                    &[value],
                    crate::lambda::LamLoc::NONE,
                )
            };
            let actions: Vec<_> = exits
                .iter()
                .enumerate()
                .map(|(i, &exit)| {
                    if exit {
                        a.static_raise(1, &[])
                    } else {
                        effect(&mut a, i as i32)
                    }
                })
                .collect();
            let info = a.add_switch(
                true,
                constants,
                true,
                [block],
                false,
                SwitchDispatch::Variant(VariantMatchingFacts {
                    tag_name: None,
                    literal_tags: literals.to_vec(),
                    block_types: kinds.to_vec(),
                }),
            );
            let actions = a.add_list(&actions);
            let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
            let body = a.switch_raw(x, actions, info);
            let handler = effect(&mut a, 9);
            let root = a.static_catch(body, 1, &[], handler);
            oracle_tests::compare(a, root);
        }
    }

    #[test]
    fn ten_thousand_nested_payload_dispatches_are_linear() {
        let mut a = LamArena::new();
        let kind = VariantBlockType::Unknown;
        let tag = VariantTag {
            name: crate::name::Name::new("Payload"),
            literal: Literal::String("Payload".into()),
        };
        let info = a.add_switch(
            true,
            [],
            true,
            [SwitchKey::Constructor(Case::Block(
                VariantBlock::Untagged {
                    tag,
                    block_type: kind.clone(),
                },
            ))],
            false,
            SwitchDispatch::Variant(VariantMatchingFacts {
                tag_name: None,
                literal_tags: vec![],
                block_types: vec![kind],
            }),
        );
        let mut root = a.const_(C::Int {
            i: 42,
            comment: None,
        });
        for _ in 0..10_000 {
            let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
            let actions = a.add_list(&[root]);
            root = a.switch_raw(x, actions, info);
        }
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let out = state.probe(Cx::returning(), root).unwrap();
        assert_eq!(state.source_steps, 20_001);
        assert_eq!(state.switch_visits, 10_000);
        assert_eq!(state.switch_comparisons, 0);
        assert_eq!(state.untagged_storage.program_steps, 10_000);
        state.complete(Cx::returning(), out);
    }

    #[test]
    fn ten_thousand_nested_payload_dispatches_lower_without_allocations() {
        let mut a = LamArena::new();
        let info = a.add_switch(
            true,
            [],
            true,
            [SwitchKey::Constructor(Case::Block(
                VariantBlock::Untagged {
                    tag: VariantTag {
                        name: crate::name::Name::new("Payload"),
                        literal: Literal::String("Payload".into()),
                    },
                    block_type: VariantBlockType::Unknown,
                },
            ))],
            false,
            SwitchDispatch::Variant(VariantMatchingFacts {
                tag_name: None,
                literal_tags: vec![],
                block_types: vec![VariantBlockType::Unknown],
            }),
        );
        let mut root = a.var(Ident::new("result", 101, crate::ident::IdentFlags::NONE));
        for _ in 0..10_000 {
            let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
            let actions = a.add_list(&[root]);
            root = a.switch_raw(x, actions, info);
        }
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let run = |s: &mut State<'_>| {
            let output = s.probe(Cx::returning(), root).unwrap();
            let output = s.realize(Cx::returning(), output);
            for node in s.statements.statements(output.stmts) {
                s.arena.release(node);
            }
            if let Some(value) = output.value {
                s.arena.release(crate::bir::lower::out::row(value));
            }
            s.statements.kill(output.stmts);
        };
        let lists = state.arena.lists.storage_shape().0;
        run(&mut state);
        state
            .arena
            .lists
            .reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
        state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
        state.untagged_dispatch.reserve_repeat();
        state.group_indices.reserve(state.group_indices.len());
        state.group_nodes.reserve(state.group_nodes.len());
        let storage = &mut state.untagged_storage;
        storage.program.values.reserve(storage.program.values.len());
        storage.actions.values.reserve(storage.actions.values.len());
        storage.states.values.reserve(storage.states.values.len());
        storage.marks.values.reserve(storage.marks.values.len());
        storage.outputs.values.reserve(storage.outputs.values.len());
        let capacities = |s: &State<'_>| {
            let d = &s.untagged_storage;
            [
                s.arena.nodes.capacity(),
                s.arena.parents.capacity(),
                s.arena.free_nodes.capacity(),
                s.arena.release_stack.capacity(),
                s.arena.lists.storage_shape().1,
                s.traversal.work.capacity(),
                s.traversal.values.capacity(),
                s.traversal.children.capacity(),
                s.group_indices.capacity(),
                s.group_nodes.capacity(),
                s.group_table.capacity(),
                s.group_heads.capacity(),
                s.group_order.capacity(),
                s.untagged.capacity(),
                d.program.values.capacity(),
                d.actions.values.capacity(),
                d.states.values.capacity(),
                d.marks.values.capacity(),
                d.outputs.values.capacity(),
                d.work.capacity(),
                d.cache.capacity(),
                d.imported.capacity(),
                d.literals.capacity(),
                d.aliases.capacity(),
            ]
        };
        let before = capacities(&state);
        let free_before = state.free.capacities();
        let graph_before = state.untagged_dispatch.capacities();
        let visits = state.source_steps;
        let programs = state.untagged_storage.program_steps;
        let grouping = state.switch_group_steps;
        let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
        println!("whole nested untagged payloads: {allocations:?}");
        assert_eq!(allocations.count_total, 0);
        assert_eq!(capacities(&state), before);
        assert_eq!(state.free.capacities(), free_before);
        assert_eq!(state.untagged_dispatch.capacities(), graph_before);
        assert_eq!(state.source_steps - visits, 20_001);
        assert_eq!(state.untagged_storage.program_steps - programs, 10_000);
        assert_eq!(state.switch_group_steps - grouping, 20_000);
    }

    #[test]
    fn ten_thousand_mixed_cases_lower_without_allocations() {
        let mut a = LamArena::new();
        let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
        let mut literals: Vec<_> = (0..9_998)
            .map(|i| Literal::String(format!("tag{i}")))
            .collect();
        let keys: Vec<_> = literals
            .iter()
            .enumerate()
            .map(|(i, literal)| {
                SwitchKey::Constructor(Case::Constant(VariantTag {
                    name: crate::name::Name::new(&format!("C{i}")),
                    literal: literal.clone(),
                }))
            })
            .collect();
        // This unnamed numeric literal must go to fallback, not the Number
        // payload. The fallback also occurs in the payload dispatch, forcing
        // cached-output copying rather than merely sharing grouped case labels.
        literals.push(Literal::Int(42));
        let kinds = vec![VariantBlockType::Number, VariantBlockType::Object];
        let blocks: Vec<_> = kinds
            .iter()
            .enumerate()
            .map(|(i, kind)| {
                SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                    tag: VariantTag {
                        name: crate::name::Name::new(&format!("B{i}")),
                        literal: Literal::String(format!("B{i}")),
                    },
                    block_type: kind.clone(),
                }))
            })
            .collect();
        let bodies: Vec<_> = (0..10_001)
            .map(|i| a.const_(C::String(format!("body{i}"))))
            .collect();
        let actions = a.add_list(&bodies);
        let header = a.add_switch(
            false,
            keys,
            false,
            blocks,
            true,
            SwitchDispatch::Variant(VariantMatchingFacts {
                tag_name: None,
                literal_tags: literals,
                block_types: kinds,
            }),
        );
        let root = a.switch_raw(x, actions, header);
        assert_mixed_allocation_free(a, root, Some((10_003, 20_002, 20_008, 10_003, 1)));
    }

    #[test]
    fn small_equals_literals_lower_without_allocations() {
        for literal in [
            Literal::String("value".into()),
            Literal::Float("1.50".into()),
            Literal::BigInt("+002".into()),
        ] {
            let mut a = LamArena::new();
            let x = a.var(Ident::new("x", 100, crate::ident::IdentFlags::NONE));
            let kinds = vec![VariantBlockType::Number, VariantBlockType::Object];
            let blocks: Vec<_> = kinds
                .iter()
                .enumerate()
                .map(|(i, kind)| {
                    SwitchKey::Constructor(Case::Block(VariantBlock::Untagged {
                        tag: VariantTag {
                            name: crate::name::Name::new(&format!("B{i}")),
                            literal: Literal::String(format!("B{i}")),
                        },
                        block_type: kind.clone(),
                    }))
                })
                .collect();
            let body: Vec<_> = (0..4)
                .map(|i| a.const_(C::String(format!("body{i}"))))
                .collect();
            let actions = a.add_list(&body);
            let key = SwitchKey::Constructor(Case::Constant(VariantTag {
                name: crate::name::Name::new("C"),
                literal: literal.clone(),
            }));
            let header = a.add_switch(
                false,
                [key],
                false,
                blocks,
                true,
                SwitchDispatch::Variant(VariantMatchingFacts {
                    tag_name: None,
                    literal_tags: vec![literal, Literal::Int(42)],
                    block_types: kinds,
                }),
            );
            let root = a.switch_raw(x, actions, header);
            assert_mixed_allocation_free(a, root, Some((6, 8, 14, 4, 1)));
        }
    }

    fn assert_mixed_allocation_free(
        a: LamArena,
        root: crate::lambda::arena::Lam,
        expected: Option<(usize, usize, usize, usize, usize)>,
    ) {
        let input = crate::bir::bridge::import_lambda(&a, root).unwrap();
        let root = input.root;
        let mut state = State::new(input);
        let run = |s: &mut State<'_>| {
            let out = s.probe(Cx::returning(), root).unwrap();
            let out = s.realize(Cx::returning(), out);
            for node in s.statements.statements(out.stmts) {
                s.arena.release(node);
            }
            if let Some(value) = out.value {
                s.arena.release(crate::bir::lower::out::row(value));
            }
            s.statements.kill(out.stmts);
        };
        let lists = state.arena.lists.storage_shape().0;
        let keys = state.arena.pools.switch_keys.len();
        run(&mut state);
        state
            .arena
            .lists
            .reserve_test_growth(state.arena.lists.storage_shape().0 - lists);
        state
            .arena
            .pools
            .switch_keys
            .reserve(state.arena.pools.switch_keys.len() - keys);
        state
            .arena
            .pools
            .switch_clauses
            .reserve(state.arena.pools.switch_clauses.len());
        state
            .arena
            .pools
            .switches
            .reserve(state.arena.pools.switches.len());
        state.free.reserve_repeat();
        state.arena.js_scope.as_mut().unwrap().reserve_repeat();
        state.untagged_dispatch.reserve_repeat();
        state.group_indices.reserve(state.group_indices.len());
        state.group_nodes.reserve(state.group_nodes.len());
        let d = &mut state.untagged_storage;
        d.program.values.reserve(d.program.values.len());
        d.actions.values.reserve(d.actions.values.len());
        d.states.values.reserve(d.states.values.len());
        d.marks.values.reserve(d.marks.values.len());
        d.outputs.values.reserve(d.outputs.values.len());
        let capacities = |s: &State<'_>| {
            let d = &s.untagged_storage;
            [
                s.arena.nodes.capacity(),
                s.arena.parents.capacity(),
                s.arena.free_nodes.capacity(),
                s.arena.release_stack.capacity(),
                s.arena.lists.storage_shape().1,
                s.arena.pools.switch_keys.capacity(),
                s.arena.pools.switch_clauses.capacity(),
                s.arena.pools.switches.capacity(),
                s.traversal.work.capacity(),
                s.traversal.values.capacity(),
                s.traversal.children.capacity(),
                s.group_indices.capacity(),
                s.group_nodes.capacity(),
                s.group_table.capacity(),
                s.group_heads.capacity(),
                s.group_order.capacity(),
                s.untagged.capacity(),
                d.program.values.capacity(),
                d.actions.values.capacity(),
                d.states.values.capacity(),
                d.marks.values.capacity(),
                d.outputs.values.capacity(),
                d.work.capacity(),
                d.cache.capacity(),
                d.aliases.capacity(),
                d.test_work.capacity(),
                d.test_values.capacity(),
                d.copied_vars.capacity(),
                s.arena.j_equal_work.capacity(),
            ]
        };
        let before = capacities(&state);
        let statements_before = state.statements.capacities();
        let imported_before = (
            state.untagged_storage.facts.capacities(),
            state.untagged_storage.imported_literals.values.capacity(),
            state.untagged_storage.imported_payloads.values.capacity(),
        );
        let graph_before = state.untagged_dispatch.capacities();
        let free_before = state.free.capacities();
        let metadata_before = state.untagged_dispatch.metadata.capacities();
        state.js.reserve_copy(&state.arena);
        let copy_before = state.js.copy_capacities();
        let counts = (
            state.source_steps,
            state.switch_group_steps,
            state.untagged_storage.program_steps,
            state.untagged_dispatch.grouping_steps(),
            state.untagged_storage.copied_outputs,
        );
        let scope_before = state.arena.js_scope.as_ref().unwrap().capacities();
        let allocations = allocation_counter::measure(|| run(&mut state));
        assert_eq!(state.arena.js_scope.as_ref().unwrap().capacities(), scope_before);
        println!(
            "mixed whole Lambda: {allocations:?}; source={}, grouping={}, program={}, planner grouping={}, copies={}",
            state.source_steps - counts.0,
            state.switch_group_steps - counts.1,
            state.untagged_storage.program_steps - counts.2,
            state.untagged_dispatch.grouping_steps() - counts.3,
            state.untagged_storage.copied_outputs - counts.4
        );
        assert_eq!(allocations.count_total, 0);
        assert_eq!(capacities(&state), before);
        assert_eq!(state.statements.capacities(), statements_before);
        assert_eq!(
            (
                state.untagged_storage.facts.capacities(),
                state.untagged_storage.imported_literals.values.capacity(),
                state.untagged_storage.imported_payloads.values.capacity()
            ),
            imported_before
        );
        assert_eq!(state.untagged_dispatch.capacities(), graph_before);
        assert_eq!(state.free.capacities(), free_before);
        assert_eq!(
            state.untagged_dispatch.metadata.capacities(),
            metadata_before
        );
        assert_eq!(
            state.js.copy_capacities(),
            copy_before
        );
        if let Some(expected) = expected {
            assert_eq!(
                (
                    state.source_steps - counts.0,
                    state.switch_group_steps - counts.1,
                    state.untagged_storage.program_steps - counts.2,
                    state.untagged_dispatch.grouping_steps() - counts.3,
                    state.untagged_storage.copied_outputs - counts.4
                ),
                expected
            );
        }
        assert!(state.untagged_storage.copied_outputs > counts.4);
    }

    #[test]
    fn ten_thousand_reserved_plan_slots_do_not_allocate() {
        let mut outputs = Pool::default();
        let empty = Output {
            run: Span::default(),
            action: NONE,
            shared: false,
            finished: Finished::False,
        };
        let mut parent = outputs.stack(10_000, empty);
        let mut child = outputs.stack(10_000, empty);
        let exercise =
            |outputs: &mut Pool<Output>, parent: &mut Run<Output>, child: &mut Run<Output>| {
                for i in 0..10_000 {
                    outputs.push(parent, Output { action: i, ..empty });
                    outputs.push(
                        child,
                        Output {
                            action: i + 10_000,
                            ..empty
                        },
                    );
                }
                for i in (0..10_000).rev() {
                    assert_eq!(outputs.pop(child).action, i + 10_000);
                    assert_eq!(outputs.pop(parent).action, i);
                }
            };
        exercise(&mut outputs, &mut parent, &mut child);
        let capacity = outputs.values.capacity();
        let allocations =
            allocation_counter::measure(|| exercise(&mut outputs, &mut parent, &mut child));
        assert_eq!(allocations.count_total, 0);
        assert_eq!(outputs.values.capacity(), capacity);
    }

    #[test]
    fn program_element_sizes() {
        assert_eq!(
            std::mem::size_of::<ImportedSpan<(dispatch::LiteralId, u32)>>(),
            8
        );
        assert_eq!(std::mem::size_of::<ImportedPlan>(), 32);
        assert_eq!(std::mem::size_of::<Plan<crate::bir::j::rows_stmt::S, <crate::bir::j::rows::Rows as crate::bir::lower::js::Js>::E>>(), 120);
        assert_eq!(std::mem::size_of::<Run<Op>>(), 12);
        assert_eq!(std::mem::size_of::<Run<Action>>(), 12);
        assert_eq!(std::mem::size_of::<ActionState<crate::bir::j::rows_stmt::S>>(), 16);
        assert_eq!(std::mem::size_of::<Untagged>(), 4);
        assert_eq!(std::mem::size_of::<Op>(), 8);
        assert_eq!(std::mem::size_of::<Work>(), 12);
        assert_eq!(std::mem::size_of::<Action>(), 16);
        assert_eq!(std::mem::size_of::<Output>(), 16);
    }
}
