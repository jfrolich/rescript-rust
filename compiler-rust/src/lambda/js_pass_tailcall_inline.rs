//! JS IR pass: tailcall inlining.
//!
//! Inlines single-use pure function bindings at their return-position call
//! sites, eliminating the intermediate function wrapper. Also tracks used/dead
//! status for variable declarations.

use ahash::{AHashMap as HashMap, AHashSet as HashSet};

use crate::ident::Ident;
use crate::js_ir::arena::{
    Block, Expr, ExprKind, FunInfo, IdentId, IdentList, JsArena, JsDepsProgram as DepsProgram,
    JsProgram as Program, Stmt, StmtKind, StmtList, StringClauseInfo, VarDecl,
};
use crate::js_ir::build::{expression_has_no_side_effects, stmt as S};
use crate::js_ir::op::UsedStats;
use crate::js_ir::walk::{
    Mapper, Visitor, each_child, map_expression_children, map_statement_children, walk_block,
};
use crate::lambda::lam_compat::LetKind;

use super::js_pass_external_shadow::var_may_change;

fn is_lexical_binding_kind(property: LetKind) -> bool {
    matches!(
        property,
        LetKind::Strict | LetKind::StrictOpt | LetKind::Alias
    )
}

/// `assignable` are the variables some `Lassign` assigns: an argument that
/// is one of them or a JS global is bound to the parameter instead of
/// replacing it in the inlined body (js_pass_tailcall_inline.ml,
/// `tailcall_inline ~assignable`). A function that is one of `twice`
/// (`LamCompiler::twice`) stays where it is.
pub(crate) fn apply_js_tailcall_inline_pass(
    mut deps: DepsProgram,
    assignable: &HashSet<Ident>,
    twice: &HashSet<Ident>,
) -> DepsProgram {
    tailcall_inline_program(&mut deps.program, assignable, twice);
    #[cfg(test)]
    if WITHOUT_DEAD.get() {
        state_dead_rests(&mut deps.program);
        empty_dead_declarations(&mut deps.program);
    }
    deps
}

#[cfg(test)]
thread_local! {
    /// Whether the pass drops what it leaves dead in the arguments of a call it
    /// inlines, which it does not map: for the tests that compare with the
    /// lowering, which leaves nothing there (THREE_TREES 11.4, T4g).
    pub(crate) static WITHOUT_DEAD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Make a dead record rest the statement of its value, also where the pass left
/// the declaration: the record-rest pass takes its fields for declared then
/// (THREE_TREES 11.4, "forms where OCaml's program does not run", 2). Every
/// other dead value stays. For the tests. One walk of the program.
#[cfg(test)]
pub(crate) fn state_dead_rests(program: &mut Program) {
    struct State;
    impl Mapper for State {
        fn statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
            if let StmtKind::Variable(v) = j.sk(stmt)
                && j.var(v).ident_info.used_stats == UsedStats::DeadNonPure
                && let Some(value) = j.var(v).value
                && matches!(j.ek(value), ExprKind::RecordRest(..))
            {
                return j.rekind_stmt(stmt, StmtKind::Exp(value));
            }
            map_statement_children(self, j, stmt)
        }
    }
    let block = std::mem::take(&mut program.block);
    program.block = State.block_items(&mut program.arena, &block);
}

/// What the pass decides about `program` before it rewrites it, per
/// declared identifier: its status, its count of `Var` occurrences, and
/// whether its declaration is one the pass keeps for inlining (used once,
/// pure, a tail callee, an inlinable function literal). For the check-mode
/// comparison with the decisions of the backend lowering
/// (`bir::shadow::compare_decisions`); the default build never calls it.
/// Three walks of the program.
pub(crate) fn decisions(program: &Program, twice: &HashSet<Ident>) -> HashMap<Ident, (UsedStats, usize, bool)> {
    let mut counter = UseCounts::default();
    walk_block(&mut counter, &program.arena, &program.block);
    let no_assignable = HashSet::default();
    let state = TailcallInlineState::new(program, &no_assignable, twice);
    let mut kept = KeptFunctions { state: &state, idents: HashSet::new() };
    walk_block(&mut kept, &program.arena, &program.block);
    let kept = kept.idents;
    state
        .statuses
        .iter()
        .map(|(ident, status)| {
            let count = counter.counts.get(ident).copied().unwrap_or(0);
            (*ident, (*status, count, kept.contains(ident)))
        })
        .collect()
}

/// Put an empty block in the place of every declaration the pass marked dead
/// and left in the tree, which it does in the arguments of a call it inlines,
/// as it does not map those, and for a function called above its declaration.
/// The block prints as the declaration does, an empty
/// line, and what stood in it reserves no name. The pass that follows removes both.
/// For the tests that compare the texts between the two passes. One walk of
/// the program.
#[cfg(test)]
pub(crate) fn empty_dead_declarations(program: &mut Program) {
    struct Empty;
    impl Mapper for Empty {
        fn statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
            if let StmtKind::Variable(v) = j.sk(stmt)
                && j.var(v).ident_info.used_stats == UsedStats::DeadPure
            {
                let empty = j.stmt_list(&[]);
                return j.stmt(StmtKind::Block(empty));
            }
            map_statement_children(self, j, stmt)
        }
    }
    program.block = Empty.block_items(&mut program.arena, &program.block);
}

fn tailcall_inline_program(program: &mut Program, assignable: &HashSet<Ident>, twice: &HashSet<Ident>) {
    let mut inliner = TailcallInlineState::new(program, assignable, twice);
    let block = std::mem::take(&mut program.block);
    program.block = inliner.block_items(&mut program.arena, &block);
    let block = program.block.clone();
    update_declaration_infos(&mut program.arena, &block, &mut |ident, info| {
        if let Some(status) = inliner.statuses.get(&ident).copied() {
            info.used_stats = status;
        }
    });
}

/// Updates the `ident_info` of every declaration of `block`, those in
/// function literals in any expression of a statement included: a test, a
/// bound, an iterable or the scrutinee of a switch as well. OCaml's passes
/// write the one mutable record a declaration and their table share
/// (`Js_op_util.update_used_stats`), so no position is out of their reach.
pub(crate) fn update_declaration_infos(
    j: &mut JsArena,
    block: &[Stmt],
    f: &mut impl FnMut(Ident, &mut crate::js_ir::op::IdentInfo),
) {
    fn list(
        j: &mut JsArena,
        l: StmtList,
        f: &mut impl FnMut(Ident, &mut crate::js_ir::op::IdentInfo),
    ) {
        // Index the arena list instead of copying it: `f` only touches
        // declaration infos, never the list pools.
        for i in 0..j.stmts(l).len() {
            let stmt = j.stmts(l)[i];
            update_declaration_infos(j, std::slice::from_ref(&stmt), f);
        }
    }
    fn expr(j: &mut JsArena, e: Expr, f: &mut impl FnMut(Ident, &mut crate::js_ir::op::IdentInfo)) {
        // Collect the outermost function bodies of `e`; their statements are
        // visited (with their own nested functions) below.
        let mut bodies = Vec::new();
        collect_outer_fun_bodies(j, e, &mut bodies);
        for body in bodies {
            list(j, body, f);
        }
    }
    for stmt in block {
        match j.sk(*stmt) {
            StmtKind::Block(b) => list(j, b, f),
            StmtKind::Variable(v) => {
                let ident = j.var(v).ident;
                f(ident, j.var_ident_info_mut(v));
                if let Some(value) = j.var(v).value {
                    expr(j, value, f);
                }
            }
            StmtKind::Exp(e) | StmtKind::Return(e) | StmtKind::Throw(e) => expr(j, e, f),
            StmtKind::If(test, t, e) => {
                expr(j, test, f);
                list(j, t, f);
                list(j, e, f);
            }
            StmtKind::While(_, test, body) => {
                expr(j, test, f);
                list(j, body, f)
            }
            StmtKind::ForRange(info) => {
                let info = j.for_range(info);
                if let Some(init) = info.init {
                    expr(j, init, f);
                }
                expr(j, info.end, f);
                list(j, info.body, f)
            }
            StmtKind::ForOf(info) | StmtKind::ForAwaitOf(info) => {
                let info = j.for_of(info);
                expr(j, info.iterable, f);
                list(j, info.body, f)
            }
            StmtKind::IntSwitch(scrutinee, info) => {
                expr(j, scrutinee, f);
                let info = j.int_switch(info).clone();
                for (_, clause) in &info.clauses {
                    list(j, clause.body, f);
                }
                if let Some(d) = info.default {
                    list(j, d, f);
                }
            }
            StmtKind::StringSwitch(scrutinee, info) => {
                expr(j, scrutinee, f);
                let bodies: Vec<StmtList> = j
                    .string_switch(info)
                    .clauses
                    .iter()
                    .map(|c| c.clause.body)
                    .collect();
                let default = j.string_switch(info).default;
                for b in bodies {
                    list(j, b, f);
                }
                if let Some(d) = default {
                    list(j, d, f);
                }
            }
            StmtKind::Try(info) => {
                let info = j.try_info(info);
                list(j, info.body, f);
                if let Some((_, b)) = info.catch {
                    list(j, b, f);
                }
                if let Some(b) = info.finally {
                    list(j, b, f);
                }
            }
            StmtKind::Debugger | StmtKind::Break(_) | StmtKind::Continue(_) => {}
        }
    }
}

/// The bodies of the functions in `e` that are not nested in another
/// function of `e`, in traversal order.
fn collect_outer_fun_bodies(a: &JsArena, e: Expr, out: &mut Vec<StmtList>) {
    if let ExprKind::Fun(f) = a.ek(e) {
        out.push(a.fun(f).body);
        return;
    }
    each_child(a, e, |child| collect_outer_fun_bodies(a, child, out));
}

#[derive(Debug)]
struct TailcallInlineState<'a> {
    /// The variables some `Lassign` assigns (`Lam_stats.assignable`).
    assignable: &'a HashSet<Ident>,
    /// The variables declared twice in one scope before each got its own
    /// identity (`LamCompiler::twice`).
    twice: &'a HashSet<Ident>,
    /// The functions of the lists the walk is in that a tail call can take,
    /// as they are in the tree now.
    inline_decls: HashMap<Ident, InlineFunctionDecl>,
    /// Functions called by the final `return f(...)` of some block: the only
    /// calls `try_inline_single_return_statement` can inline, so the only
    /// declarations whose bodies are worth keeping in `inline_decls`.
    tail_callees: HashSet<Ident>,
    statuses: HashMap<Ident, UsedStats>,
    active_decls: Vec<Ident>,
}

/// An inlineable function: handles to its parameters and body, shared with
/// the function literal itself.
#[derive(Debug, Clone, Copy)]
struct InlineFunctionDecl {
    params: IdentList,
    loop_params: Option<IdentList>,
    body: StmtList,
}

impl InlineFunctionDecl {
    /// `None` for a method, an async function or one with a directive.
    fn of(info: FunInfo) -> Option<Self> {
        let FunInfo { is_method, params, loop_params, body, async_, directive, return_unit: _ } = info;
        (!is_method && !async_ && directive.is_none()).then_some(Self { params, loop_params, body })
    }
}

impl<'a> TailcallInlineState<'a> {
    fn new(program: &Program, assignable: &'a HashSet<Ident>, twice: &'a HashSet<Ident>) -> Self {
        let a = &program.arena;
        let mut counter = UseCounts::default();
        walk_block(&mut counter, a, &program.block);
        let UseCounts { decls, counts } = counter;

        let mut statuses = HashMap::with_capacity(decls.len());
        for (ident, pure) in &decls {
            let count = counts.get(ident).copied().unwrap_or(0);
            let exported = program.export_set.contains(ident);
            let status = if exported {
                UsedStats::Exported
            } else if count == 0 {
                if *pure {
                    UsedStats::DeadPure
                } else {
                    UsedStats::DeadNonPure
                }
            } else if count == 1 && *pure {
                UsedStats::OncePure
            } else {
                UsedStats::Used
            };
            statuses.insert(*ident, status);
        }

        let tail_callees = collect_tail_callees(a, &program.block);
        Self {
            assignable,
            twice,
            inline_decls: HashMap::new(),
            tail_callees,
            statuses,
            active_decls: Vec::new(),
        }
    }

    /// The function `decl` binds when a tail call can take it: used once,
    /// the callee of a tail call, and a literal that can be inlined. Not one
    /// of `twice`: OCaml counts the uses of both, and the parameters of both
    /// would be declared in the scope they share.
    fn inlinable(&self, a: &JsArena, decl: &VarDecl) -> Option<InlineFunctionDecl> {
        let function = inline_function_decl_from_variable(a, decl)?;
        (self.tail_callees.contains(&decl.ident)
            && self.statuses.get(&decl.ident) == Some(&UsedStats::OncePure)
            && !self.twice.contains(&decl.ident))
        .then_some(function)
    }

    fn transform_statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
        let StmtKind::Variable(v) = j.sk(stmt) else {
            return map_statement_children(self, j, stmt);
        };
        let mut decl = j.var(v).clone();
        let status = self
            .statuses
            .get(&decl.ident)
            .copied()
            .unwrap_or(UsedStats::Used);
        match status {
            // js_pass_tailcall_inline.ml:189-192: an empty block, which counts
            // where the printer asks for a body of one statement, or the value.
            // Both are new statements, without the position of the declaration,
            // and what stood in the declaration is not mapped: a dead copy of a
            // function must not take the only call of another.
            UsedStats::DeadPure => return S::block(&[], j),
            UsedStats::DeadNonPure => {
                return match decl.value {
                    Some(value) => S::exp(value, j),
                    // js_pass_flatten_and_mark_dead.ml:190 keeps the position.
                    None => {
                        let empty = j.empty_block();
                        j.rekind_stmt(stmt, StmtKind::Block(empty))
                    }
                };
            }
            _ => {}
        }
        if let Some(value) = decl.value {
            self.active_decls.push(decl.ident);
            decl.value = Some(self.expression(j, value));
            self.active_decls.pop();
        }
        // OCaml rewrites a variable declaration first, then stores the
        // rewritten declaration back into the stats table: a call above it
        // takes that one (`compiler/core/js_pass_tailcall_inline.ml:120-129`).
        if let Some(function) = self.inlinable(j, &decl) {
            self.inline_decls.insert(decl.ident, function);
        }
        decl.ident_info.used_stats = status;
        let v = j.var_id(decl);
        j.rekind_stmt(stmt, StmtKind::Variable(v))
    }

    fn try_inline_single_return_statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Option<Block> {
        let StmtKind::Return(expr) = j.sk(stmt) else {
            return None;
        };
        let ExprKind::Call(func, args, _) = j.ek(expr) else {
            return None;
        };
        match j.ek(func) {
            ExprKind::Var(id) => self.inline_named_call(j, &j.ident(id), args, stmt),
            ExprKind::Fun(f) => {
                let function = InlineFunctionDecl::of(j.fun(f))?;
                (j.ident_slice(function.params).len() == j.exprs(args).len())
                    .then(|| self.inline_function_call(j, function, args))
            }
            _ => None,
        }
    }

    /// What the pass makes of `stmt`, `return ident(args)`; `None` when it
    /// takes no function there. Cost: that of mapping the function's body.
    fn inline_named_call(
        &mut self,
        j: &mut JsArena,
        ident: &Ident,
        args: crate::js_ir::arena::ExprList,
        stmt: Stmt,
    ) -> Option<Block> {
        if self.statuses.get(ident).copied() != Some(UsedStats::OncePure) {
            return None;
        }
        // `when Ext_list.same_length params args` (js_pass_tailcall_inline.ml:185)
        // is checked against the stored declaration without consuming it.
        let decl = *self.inline_decls.get(ident)?;
        if j.ident_slice(decl.params).len() != j.exprs(args).len() {
            return None;
        }
        self.statuses.insert(*ident, UsedStats::DeadPure);
        // The only call of the function stands in the function itself, or in
        // others that are taken into it: nothing else calls it. OCaml takes it
        // there too, from its table, and marks the declaration it is mapping
        // (js_pass_tailcall_inline.ml:262), which the next pass removes. So
        // does this mark; the arguments are not mapped, as in OCaml.
        if self.active_decls.iter().any(|active| active.same(ident)) {
            return Some(vec![stmt]);
        }
        self.inline_decls.remove(ident);
        Some(self.inline_function_call(j, decl, args))
    }

    fn inline_function_call(
        &mut self,
        j: &mut JsArena,
        function: InlineFunctionDecl,
        args: crate::js_ir::arena::ExprList,
    ) -> Block {
        // OCaml re-transforms the stored, already transformed body at the
        // call site but binds the arguments as they are, so a function
        // passed as an argument keeps the calls in its body
        // (`compiler/core/js_pass_tailcall_inline.ml:186-192`).
        let body = j.block_vec(function.body);
        let processed_body = self.block_items(j, &body);
        let params = j.ident_slice(function.params).to_vec();
        let loop_params = function.loop_params.map_or(vec![], |list| j.ident_slice(list).to_vec());
        let args = j.expr_vec(args);
        inline_tailcall_call(j, self.assignable, &loop_params, &params, args, processed_body)
    }
}

impl Mapper for TailcallInlineState<'_> {
    fn block(&mut self, j: &mut JsArena, block: StmtList) -> StmtList {
        crate::js_ir::walk::map_block_with_items(self, j, block)
    }

    fn block_items(&mut self, j: &mut JsArena, block: &[Stmt]) -> Vec<Stmt> {
        // The functions of the list as they are now. When a list is mapped
        // again, parameters may have been replaced in them since; OCaml keeps
        // the function from before that, which reads a parameter that is gone.
        if !self.tail_callees.is_empty() {
            for stmt in block {
                if let StmtKind::Variable(v) = j.sk(*stmt)
                    && let Some(function) = self.inlinable(j, j.var(v))
                {
                    self.inline_decls.insert(j.var(v).ident, function);
                }
            }
        }
        // `self.statement self x :: self.block self xs`
        // (`compiler/core/js_pass_tailcall_inline.ml:306`): OCaml evaluates
        // the tail first, so a list is mapped from its last statement to its
        // first. A call takes the functions declared above it before their
        // declarations are reached, which are dead then.
        let Some((last, above)) = block.split_last() else {
            return Vec::new();
        };
        let mut transformed = Vec::with_capacity(block.len());
        match self.try_inline_single_return_statement(j, *last) {
            Some(inlined) => transformed.extend(inlined.into_iter().rev()),
            None => transformed.push(self.transform_statement(j, *last)),
        }
        for stmt in above.iter().rev() {
            transformed.push(self.transform_statement(j, *stmt));
        }
        transformed.reverse();
        transformed
    }
}

/// Counts the uses of each local and records each declaration's purity.
#[derive(Default)]
pub(crate) struct UseCounts {
    pub(crate) decls: HashMap<Ident, bool>,
    pub(crate) counts: HashMap<Ident, usize>,
}

impl Visitor for UseCounts {
    fn visit_expression(&mut self, a: &JsArena, e: Expr) {
        if let ExprKind::Var(id) = a.ek(e) {
            *self.counts.entry(a.ident(id)).or_insert(0) += 1;
        }
    }

    /// A range loop uses its variable: when the first value is declared
    /// before the loop, the loop reads and writes that declaration even if
    /// its body does not (`js_pass_get_used.ml:70`, `ident` counts the
    /// iterator's `for_ident` visit). One count per range loop.
    fn visit_range_variable(&mut self, a: &JsArena, ident: IdentId) {
        *self.counts.entry(a.ident(ident)).or_insert(0) += 1;
    }

    fn visit_declaration(&mut self, a: &JsArena, decl: &VarDecl) {
        self.decls.insert(
            decl.ident,
            decl.value.is_some_and(|v| expression_has_no_side_effects(a, v)),
        );
    }
}

fn inline_function_decl_from_variable(a: &JsArena, decl: &VarDecl) -> Option<InlineFunctionDecl> {
    if !is_lexical_binding_kind(decl.property) {
        return None;
    }
    let ExprKind::Fun(f) = a.ek(decl.value?) else {
        return None;
    };
    InlineFunctionDecl::of(a.fun(f))
}

/// The functions a tail call can take, for [`decisions`].
struct KeptFunctions<'s, 'a> {
    state: &'s TailcallInlineState<'a>,
    idents: HashSet<Ident>,
}

impl Visitor for KeptFunctions<'_, '_> {
    fn visit_declaration(&mut self, a: &JsArena, decl: &VarDecl) {
        if self.state.inlinable(a, decl).is_some() {
            self.idents.insert(decl.ident);
        }
    }
}

/// `loop_params` are the parameters a self tail call of the function assigns,
/// in the order of `params` (`FunInfo::loop_params`). They are declared,
/// whether or not such an assignment is left in the body: OCaml reads the mask
/// made while the loop was compiled (`Js_fun_env.no_tailcall`).
fn inline_tailcall_call(
    j: &mut JsArena,
    assignable: &HashSet<Ident>,
    loop_params: &[Ident],
    params: &[Ident],
    args: Vec<Expr>,
    body: Block,
) -> Block {
    let mut bindings = Vec::new();
    let mut substitution = InlineSubstitution::default();

    let mut loop_params = loop_params.iter().peekable();
    for (param, arg) in params.iter().copied().zip(args) {
        if loop_params.next_if(|loop_param| loop_param.same(&param)).is_none() {
            // An argument that may change before the inlined body reads the
            // parameter is bound like other expressions
            // (js_pass_tailcall_inline.ml, `inline_call`).
            if let ExprKind::Var(id) = j.ek(arg)
                && !var_may_change(assignable, &j.ident(id))
            {
                substitution.vars.insert(param, j.ident(id));
                continue;
            }
            if is_substitutable_constant(j, arg) {
                substitution.consts.insert(param, arg);
                continue;
            }
        }

        bindings.push(S::define(param, Some(arg), LetKind::Variable, j));
    }

    let body = if substitution.vars.is_empty() && substitution.consts.is_empty() {
        body
    } else {
        SubstituteInline { substitution }.block_items(j, &body)
    };

    bindings.into_iter().chain(body).collect()
}

/// The substitution that inlining a tail call applies to the callee body:
/// each parameter bound to a variable is renamed to it, and each parameter
/// bound to a substitutable constant is replaced by the constant. Both apply
/// only to parameters no self tail call assigns, so every occurrence of such
/// a parameter is a read.
#[derive(Clone, Default)]
struct InlineSubstitution {
    vars: HashMap<Ident, Ident>,
    consts: HashMap<Ident, Expr>,
}

impl InlineSubstitution {
    fn remove(&mut self, ident: &Ident) {
        self.vars.remove(ident);
        self.consts.remove(ident);
    }
}

/// js_pass_tailcall_inline.ml `is_substitutable_constant`: constants that are
/// as cheap to repeat as the variable they replace: they allocate nothing,
/// have no side effect, and print short.
fn is_substitutable_constant(j: &JsArena, expr: Expr) -> bool {
    matches!(
        j.ek(expr),
        ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::Undefined { .. } | ExprKind::Null
    )
}

/// js_pass_tailcall_inline.ml `substituted_truth`: the truth value of a
/// condition that is a parameter replaced by a boolean or integer constant, or
/// its negation. Only such conditions are decided while substituting: the
/// substitution is what made them constant.
fn substituted_truth(j: &JsArena, consts: &HashMap<Ident, Expr>, expr: Expr) -> Option<bool> {
    match j.ek(expr) {
        ExprKind::Var(id) => match consts.get(&j.ident(id)).map(|c| j.ek(*c)) {
            Some(ExprKind::Bool(b)) => Some(b),
            Some(ExprKind::Number(n)) => match j.number(n) {
                crate::js_ir::op::Number::Int { i, .. } => Some(*i != 0),
                _ => None,
            },
            _ => None,
        },
        ExprKind::JsNot(inner) => substituted_truth(j, consts, inner).map(|b| !b),
        _ => None,
    }
}

/// Renames inlined parameters, respecting shadowing by inner bindings.
struct SubstituteInline {
    substitution: InlineSubstitution,
}

impl SubstituteInline {
    /// Maps `block` with `shadowed` removed from the substitution.
    fn pruned_block(&mut self, j: &mut JsArena, block: StmtList, shadowed: &[Ident]) -> StmtList {
        let saved = self.substitution.clone();
        for ident in shadowed {
            self.substitution.remove(ident);
        }
        let block = self.block(j, block);
        self.substitution = saved;
        block
    }
}

impl Mapper for SubstituteInline {
    fn block(&mut self, j: &mut JsArena, block: StmtList) -> StmtList {
        crate::js_ir::walk::map_block_with_items(self, j, block)
    }

    fn block_items(&mut self, j: &mut JsArena, block: &[Stmt]) -> Vec<Stmt> {
        let saved = self.substitution.clone();
        let mut rewritten = Vec::with_capacity(block.len());
        for stmt in block {
            let stmt = self.statement(j, *stmt);
            if let StmtKind::Variable(v) = j.sk(stmt) {
                let ident = j.var(v).ident;
                self.substitution.remove(&ident);
            }
            rewritten.push(stmt);
        }
        self.substitution = saved;
        rewritten
    }

    fn statement(&mut self, j: &mut JsArena, stmt: Stmt) -> Stmt {
        // A conditional whose condition becomes a constant keeps only the
        // branch it takes.
        if let StmtKind::If(pred, ifso, ifnot) = j.sk(stmt)
            && let Some(truth) = substituted_truth(j, &self.substitution.consts, pred)
        {
            let branch = j.block_vec(if truth { ifso } else { ifnot });
            let branch = self.block_items(j, &branch);
            return S::block(&branch, j);
        }
        match j.sk(stmt) {
            StmtKind::ForRange(id) => {
                let info = j.for_range(id);
                let init = info.init.map(|e| self.expression(j, e));
                let end = self.expression(j, info.end);
                let ident = j.ident(info.ident);
                let body = self.pruned_block(j, info.body, &[ident]);
                let id = j.for_range_id(crate::js_ir::arena::ForRangeInfo {
                    init,
                    end,
                    body,
                    ..info
                });
                j.rekind_stmt(stmt, StmtKind::ForRange(id))
            }
            StmtKind::ForOf(id) | StmtKind::ForAwaitOf(id) => {
                let info = j.for_of(id);
                let iterable = self.expression(j, info.iterable);
                let ident = j.ident(info.ident);
                let body = self.pruned_block(j, info.body, &[ident]);
                let new = j.for_of_id(crate::js_ir::arena::ForOfInfo {
                    iterable,
                    body,
                    ..info
                });
                let kind = if matches!(j.sk(stmt), StmtKind::ForOf(_)) {
                    StmtKind::ForOf(new)
                } else {
                    StmtKind::ForAwaitOf(new)
                };
                j.rekind_stmt(stmt, kind)
            }
            StmtKind::StringSwitch(test, id) => {
                let test = self.expression(j, test);
                let info = j.string_switch(id).clone();
                let clauses = info
                    .clauses
                    .iter()
                    .map(|c| {
                        let body = self.block(j, c.clause.body);
                        StringClauseInfo {
                            tag_type: c.tag_type.clone(),
                            clause: crate::js_ir::arena::Clause {
                                body,
                                ..c.clause
                            },
                        }
                    })
                    .collect();
                let default = info.default.map(|d| self.block(j, d));
                let id =
                    j.string_switch_id(crate::js_ir::arena::StringSwitchInfo { clauses, default });
                j.rekind_stmt(stmt, StmtKind::StringSwitch(test, id))
            }
            StmtKind::Try(id) => {
                let info = j.try_info(id);
                let body = self.block(j, info.body);
                let catch = info.catch.map(|(ident, b)| {
                    let shadow = j.ident(ident);
                    (ident, self.pruned_block(j, b, &[shadow]))
                });
                let finally = info.finally.map(|b| self.block(j, b));
                let id = j.try_id(crate::js_ir::arena::TryInfo {
                    body,
                    catch,
                    finally,
                });
                j.rekind_stmt(stmt, StmtKind::Try(id))
            }
            _ => map_statement_children(self, j, stmt),
        }
    }

    fn expression(&mut self, j: &mut JsArena, expr: Expr) -> Expr {
        match j.ek(expr) {
            ExprKind::Var(id) => {
                if let Some(constant) = self.substitution.consts.get(&j.ident(id)) {
                    return *constant;
                }
            }
            ExprKind::Cond(pred, ifso, ifnot) => {
                if let Some(truth) = substituted_truth(j, &self.substitution.consts, pred) {
                    return self.expression(j, if truth { ifso } else { ifnot });
                }
            }
            ExprKind::JsNot(pred) => {
                if let Some(truth) = substituted_truth(j, &self.substitution.consts, pred) {
                    return crate::js_ir::build::exp::bool(!truth, j);
                }
            }
            _ => {}
        }
        match j.ek(expr) {
            ExprKind::Var(id) => match self.substitution.vars.get(&j.ident(id)).copied() {
                Some(target) => {
                    let target = j.ident_id(target);
                    j.rekind_expr(expr, ExprKind::Var(target))
                }
                None => expr,
            },
            ExprKind::Fun(f) => {
                let info = j.fun(f);
                let params = j.ident_slice(info.params).to_vec();
                let body = self.pruned_block(j, info.body, &params);
                if body == info.body {
                    return expr;
                }
                let f = j.fun_id(FunInfo { body, ..info });
                j.rekind_expr(expr, ExprKind::Fun(f))
            }
            _ => map_expression_children(self, j, expr),
        }
    }
}

/// Callees of the final `return f(...)` statement of every block.
fn collect_tail_callees(a: &JsArena, block: &[Stmt]) -> HashSet<Ident> {
    struct TailCallees(HashSet<Ident>);
    impl Visitor for TailCallees {
        fn visit_block(&mut self, a: &JsArena, block: &[Stmt]) {
            if let Some(last) = block.last()
                && let StmtKind::Return(e) = a.sk(*last)
                && let ExprKind::Call(func, _, _) = a.ek(e)
                && let ExprKind::Var(id) = a.ek(func)
            {
                self.0.insert(a.ident(id));
            }
        }
    }
    let mut callees = TailCallees(HashSet::new());
    walk_block(&mut callees, a, block);
    callees.0
}

#[cfg(test)]
mod source_loc_tests {
    use super::*;
    use crate::js_ir::build::exp as E;

    #[test]
    fn int_switch_clause_keeps_source_loc() {
        // Js_record_map (js_record_map.ml:200-202) rebuilds case clauses with
        // their original `source_loc`.
        let mut j = JsArena::new();
        let mut clause = S::clause(&[], true, &mut j);
        clause.source_loc = Some(crate::lambda::LamLoc::NONE);
        let zero = E::int(0, &mut j);
        // Built raw: `S::int_switch` would fold the literal scrutinee.
        let info = j.int_switch_id(crate::js_ir::arena::IntSwitchInfo {
            clauses: vec![(0, clause)],
            default: None,
        });
        let switch = j.stmt(StmtKind::IntSwitch(zero, info));
        let mut program = Program {
            arena: j,
            block: vec![switch],
            exports: vec![],
            export_set: Default::default(),
        };

        tailcall_inline_program(&mut program, &HashSet::default(), &HashSet::default());

        let a = &program.arena;
        let StmtKind::IntSwitch(_, info) = a.sk(program.block[0]) else {
            panic!("expected an int switch");
        };
        assert!(a.int_switch(info).clauses[0].1.source_loc.is_some());
    }

    #[test]
    fn a_declaration_is_updated_wherever_its_function_literal_stands() {
        use crate::ident::IdentFlags;
        use crate::js_ir::ForDirection;
        let mut j = JsArena::new();
        let mut count = 0;
        let loop_variable = Ident::new("i", 1000, IdentFlags::NONE);
        // `() => { let d = 1; }`, with a `d` of its own.
        let mut literal = |j: &mut JsArena| {
            count += 1;
            let one = E::int(1, j);
            let declared = Ident::new("d", count, IdentFlags::NONE);
            let declaration = S::define(declared, Some(one), LetKind::Strict, j);
            crate::lambda::js_exp_make::fun_expr(false, &[], &[declaration], false, false, j)
        };
        let mut block = Vec::new();
        // A statement of each kind, with a literal in each expression and a
        // statement holding one in each of its lists.
        let list = |j: &mut JsArena, value: Expr| {
            let statement = j.stmt(StmtKind::Exp(value));
            j.stmt_list(&[statement])
        };
        for make in [StmtKind::Exp, StmtKind::Return, StmtKind::Throw] {
            let value = literal(&mut j);
            block.push(j.stmt(make(value)));
        }
        let value = literal(&mut j);
        let holder = Ident::new("holder", 2000, IdentFlags::NONE);
        block.push(S::define(holder, Some(value), LetKind::Strict, &mut j));
        let value = literal(&mut j);
        let inner = list(&mut j, value);
        block.push(j.stmt(StmtKind::Block(inner)));
        let [test, yes, no] = std::array::from_fn(|_| literal(&mut j));
        let (yes, no) = (list(&mut j, yes), list(&mut j, no));
        block.push(j.stmt(StmtKind::If(test, yes, no)));
        let [test, body] = std::array::from_fn(|_| literal(&mut j));
        let body = list(&mut j, body);
        block.push(j.stmt(StmtKind::While(None, test, body)));
        let ident = j.ident_id(loop_variable);
        let [init, end, body] = std::array::from_fn(|_| literal(&mut j));
        let body = list(&mut j, body);
        let range = j.for_range_id(crate::js_ir::arena::ForRangeInfo {
            label: None, init: Some(init), end, ident, direction: ForDirection::Upto, body,
        });
        block.push(j.stmt(StmtKind::ForRange(range)));
        for make in [StmtKind::ForOf, StmtKind::ForAwaitOf] {
            let [iterable, body] = std::array::from_fn(|_| literal(&mut j));
            let body = list(&mut j, body);
            let info = j.for_of_id(crate::js_ir::arena::ForOfInfo { label: None, ident, iterable, body });
            block.push(j.stmt(make(info)));
        }
        let clause = |body| crate::js_ir::arena::Clause { body, should_break: true, comment: None, source_loc: None };
        let [scrutinee, one, default] = std::array::from_fn(|_| literal(&mut j));
        let (one, default) = (list(&mut j, one), list(&mut j, default));
        let info = j.int_switch_id(crate::js_ir::arena::IntSwitchInfo { clauses: vec![(1, clause(one))], default: Some(default) });
        block.push(j.stmt(StmtKind::IntSwitch(scrutinee, info)));
        let [scrutinee, one, default] = std::array::from_fn(|_| literal(&mut j));
        let (one, default) = (list(&mut j, one), list(&mut j, default));
        let info = j.string_switch_id(crate::js_ir::arena::StringSwitchInfo {
            clauses: vec![StringClauseInfo { tag_type: crate::lambda::SwitchCaseTag::String("a".into()), clause: clause(one) }],
            default: Some(default),
        });
        block.push(j.stmt(StmtKind::StringSwitch(scrutinee, info)));
        let [body, catch, finally] = std::array::from_fn(|_| literal(&mut j));
        let (body, catch, finally) = (list(&mut j, body), list(&mut j, catch), list(&mut j, finally));
        let info = j.try_id(crate::js_ir::arena::TryInfo { body, catch: Some((ident, catch)), finally: Some(finally) });
        block.push(j.stmt(StmtKind::Try(info)));

        let mut reached = Vec::new();
        update_declaration_infos(&mut j, &block, &mut |ident, _| {
            if ident.name() == "d" {
                reached.push(ident.stamp());
            }
        });
        reached.sort_unstable();
        assert_eq!(reached, (1..=count).collect::<Vec<_>>());
    }

    #[test]
    fn a_range_loop_uses_its_held_variable() {
        // js_pass_get_used.ml:70 counts the loop's `for_ident` visit.
        let mut program = held_range_loop(call_f);
        tailcall_inline_program(&mut program, &HashSet::default(), &HashSet::default());
        let StmtKind::Variable(v) = program.arena.sk(program.block[0]) else { panic!("a declaration") };
        assert_eq!(program.arena.var(v).ident_info.used_stats, UsedStats::Used);
    }

    /// `let i = <start>; for (; i <= 3; ++i) { <effect> }`: the loop's first
    /// value held before it, the body not reading `i`.
    fn held_range_loop(start: impl FnOnce(&mut JsArena) -> Expr) -> Program {
        use crate::ident::IdentFlags;
        use crate::js_ir::ForDirection;
        use crate::js_ir::build::{exp as E, stmt as S};
        let mut j = JsArena::new();
        let i = Ident::new("i", 1, IdentFlags::NONE);
        let start = start(&mut j);
        let declare = S::define(i, Some(start), LetKind::Variable, &mut j);
        let end = E::int(3, &mut j);
        let g = E::var(Ident::new("g", 2, IdentFlags::NONE), &mut j);
        let call = E::call(g, &[], Default::default(), &mut j);
        let effect = j.stmt(StmtKind::Exp(call));
        let range = S::for_range(None, None, end, i, ForDirection::Upto, &[effect], &mut j);
        Program { arena: j, block: vec![declare, range], exports: vec![], export_set: Default::default() }
    }

    /// `f()`.
    fn call_f(j: &mut JsArena) -> Expr {
        use crate::js_ir::build::exp as E;
        let f = E::var(Ident::new("f", 3, crate::ident::IdentFlags::NONE), j);
        E::call(f, &[], Default::default(), j)
    }
}
