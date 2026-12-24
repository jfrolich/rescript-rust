//! The decisions of the seal (THREE_TREES 11.4, "T6e: the print forms").
use super::super::builder_file::tests::{built, legacy_text, reformatted};
use super::super::program::FileOptions;
use crate::ident::{Ident, IdentFlags};
use crate::js_ir::arena::*;
use crate::js_ir::op::{BinOp, IdentInfo, MutableFlag, Number, UsedStats};
use crate::js_ir::{CallArity, CallInfo, CallKind, ForDirection, ModuleFormat, ModulePathResolver};
use crate::lambda::SwitchCaseTag;
use crate::lambda::lam_compat::LetKind;

/// Random units of JS IR, the same for the same seed. Every reference is to a
/// variable in scope, `return`, `break` and `await` stand where they may.
struct Random {
    state: u64,
    a: JsArena,
    scope: Vec<(Ident, Bound)>,
    stamp: i32,
    /// What the statement in hand is in.
    at: At,
    preserve: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Bound {
    Value,
    Parameter,
    /// A function of as many parameters.
    Function(u32),
}

#[derive(Clone, Copy, Default)]
struct At {
    function: bool,
    /// `await` may stand here: the top of a module, or an async function.
    awaits: bool,
    loops: bool,
    /// In a function that returns the unit value.
    unit: bool,
    /// A block among the statements of the unit.
    top_block: bool,
    depth: u32,
}

const NAMES: [&str; 5] = ["a", "b", "f", "x", "self"];

impl Random {
    fn new(seed: u64) -> Self {
        let at = At { awaits: true, ..At::default() };
        Random { state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, a: JsArena::default(), scope: vec![], stamp: 1, at, preserve: seed % 4 == 0 }
    }
    fn below(&mut self, n: u32) -> u32 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        ((self.state >> 33) % u64::from(n)) as u32
    }
    fn once_in(&mut self, n: u32) -> bool {
        self.below(n) == 0
    }
    fn bind(&mut self, bound: Bound) -> Ident {
        self.stamp += 1;
        let id = Ident::new(NAMES[self.below(5) as usize], self.stamp, IdentFlags::NONE);
        self.scope.push((id, bound));
        id
    }
    fn var(&mut self, id: Ident) -> Expr {
        let id = self.a.ident_id(id);
        self.a.expr(ExprKind::Var(id))
    }
    fn global(&mut self, name: &str) -> Expr {
        self.var(Ident::new(name, 0, IdentFlags::JS))
    }
    fn undefined(&mut self, is_unit: bool) -> Expr {
        self.a.expr(ExprKind::Undefined { is_unit })
    }
    fn number(&mut self, n: i32) -> Expr {
        let n = self.a.number_id(Number::int(n));
        self.a.expr(ExprKind::Number(n))
    }
    fn call(&mut self, callee: Expr, args: &[Expr], full: bool) -> Expr {
        let info = if full { CallInfo { kind: CallKind::MlCall, arity: CallArity::Full, ..CallInfo::default() } } else { CallInfo::default() };
        let info = self.a.call_id(info);
        let args = self.a.expr_list(args);
        self.a.expr(ExprKind::Call(callee, args, info))
    }
    fn effect(&mut self) -> Expr {
        let name = ["g", "h", "k"][self.below(3) as usize];
        let callee = self.global(name);
        self.call(callee, &[], false)
    }

    fn leaf(&mut self) -> Expr {
        match self.below(9) {
            0 => self.number(7),
            1 => {
                let text = self.a.str("text");
                self.a.expr(ExprKind::Str(text))
            }
            2 => self.a.expr(ExprKind::Bool(true)),
            3 => {
                let unit = self.once_in(2);
                self.undefined(unit)
            }
            4 | 5 => self.effect(),
            _ if self.scope.is_empty() => self.global("g"),
            _ => {
                let at = self.below(self.scope.len() as u32) as usize;
                self.var(self.scope[at].0)
            }
        }
    }

    fn values(&mut self, most: u32, depth: u32) -> Vec<Expr> {
        (0..self.below(most + 1)).map(|_| self.value(depth)).collect()
    }

    /// The object of a member read or a callee.
    fn target(&mut self) -> Expr {
        match self.below(3) {
            0 => self.effect(),
            1 => self.global("g"),
            _ if self.scope.is_empty() => self.global("h"),
            _ => {
                let at = self.below(self.scope.len() as u32) as usize;
                self.var(self.scope[at].0)
            }
        }
    }

    /// A value where nothing stands around it: a function or an object that
    /// is an operand has no parentheses in the legacy text.
    fn value(&mut self, depth: u32) -> Expr {
        if depth == 0 {
            return self.leaf();
        }
        let kind = match self.below(10) {
            0 | 1 => return self.function(),
            2 => {
                let items = self.values(3, depth - 1);
                ExprKind::Array(self.a.expr_list(&items), MutableFlag::Mutable)
            }
            3 => {
                let values = self.values(2, depth - 1);
                let props: Vec<_> = values.into_iter().zip(["p", "q"]).map(|(value, name)| (PropName::Lit(self.a.str(name)), value)).collect();
                ExprKind::Object(self.a.prop_list(&props))
            }
            4 => {
                let value = self.value(depth - 1);
                if matches!(self.a.ek(value), ExprKind::Seq(..)) {
                    return value;
                }
                ExprKind::OptionalBlock(value, true)
            }
            5 => return self.element(depth - 1),
            _ => return self.expr(depth),
        };
        self.a.expr(kind)
    }

    fn expr(&mut self, depth: u32) -> Expr {
        if depth == 0 {
            return self.leaf();
        }
        let depth = depth - 1;
        let kind = match self.below(18) {
            0..=2 => {
                let op = [BinOp::And, BinOp::Or, BinOp::Bor][self.below(3) as usize];
                ExprKind::Bin(op, self.expr(depth), self.expr(depth))
            }
            3 | 4 => {
                // No `<`: `reformat` does not parse it after an element.
                let op = [BinOp::Plus, BinOp::NotEqEq, BinOp::EqEqEq, BinOp::Mul][self.below(4) as usize];
                ExprKind::Bin(op, self.expr(depth), self.expr(depth))
            }
            5..=7 => ExprKind::Seq(self.expr(depth), self.expr(depth)),
            8 => ExprKind::JsNot(self.expr(depth)),
            9 => ExprKind::Cond(self.expr(depth), self.expr(depth), self.expr(depth)),
            10..=12 => {
                let (callee, args) = (self.target(), self.values(3, depth));
                return self.call(callee, &args, false);
            }
            13 => {
                let name = self.a.str("field");
                ExprKind::StaticIndex(self.target(), name, FieldPos::new(None))
            }
            14 => ExprKind::ArrayIndex(self.target(), self.expr(depth)),
            15 if self.at.awaits => ExprKind::Await(self.target()),
            16 => ExprKind::Typeof(self.target()),
            _ => return self.element(depth),
        };
        self.a.expr(kind)
    }

    fn element(&mut self, depth: u32) -> Expr {
        let callee = self.global("jsx");
        let text = self.a.str("p");
        let tag = self.a.expr(ExprKind::Str(text));
        let props = if self.once_in(2) { vec![(PropName::Lit(self.a.str("name")), self.value(depth))] } else { vec![] };
        let props = self.a.prop_list(&props);
        let children = match self.below(3) {
            0 => None,
            1 => Some(vec![self.value(depth)]),
            _ => Some(vec![self.value(depth), self.element(0)]),
        };
        let children = if depth == 0 { None } else { children };
        let multi = children.as_ref().is_some_and(|children| children.len() > 1);
        let children = children.map(|children| self.a.expr_list(&children));
        let info = JsxInfo { callee, tag, spread: None, props, children, key: None, multi, fragment: false };
        let info = self.a.jsx_id(info);
        self.a.expr(ExprKind::Jsx(info))
    }

    fn function(&mut self) -> Expr {
        let is_method = self.once_in(6);
        self.function_of(is_method, 0).0
    }

    /// A function and the number of its parameters; one that only calls
    /// another often.
    fn function_of(&mut self, is_method: bool, least: u32) -> (Expr, u32) {
        let (outer, scope) = (self.at, self.scope.len());
        let count = least + self.below(3) + u32::from(is_method);
        let params: Vec<_> = (0..count).map(|_| self.bind(Bound::Parameter)).collect();
        let async_ = !is_method && self.once_in(6);
        self.at = At { function: true, awaits: async_, unit: self.once_in(3), loops: false, top_block: false, depth: outer.depth + 1 };
        let callee = self.scope.iter().rposition(|(_, bound)| *bound == Bound::Function(count));
        let forwards = callee.filter(|_| self.once_in(2));
        let body = if let Some(callee) = forwards {
            let mut args: Vec<_> = params.iter().map(|id| self.var(*id)).collect();
            if count > 1 && self.once_in(4) {
                args.swap(0, 1);
            }
            let callee = self.var(self.scope[callee].0);
            let full = !self.once_in(4);
            let call = self.call(callee, &args, full);
            vec![self.a.stmt(StmtKind::Return(call))]
        } else {
            self.body()
        };
        let only_undefined = matches!(body[..], [only] if matches!(self.a.sk(only), StmtKind::Return(e) if matches!(self.a.ek(e), ExprKind::Undefined { .. })));
        // The legacy printer keeps the directive there, OCaml does not.
        let directive = (!only_undefined && self.once_in(8)).then(|| self.a.str("'use x'"));
        let (params, body) = (self.a.ident_list(&params), self.a.stmt_list(&body));
        let info = FunInfo { is_method, params, loop_params: None, body, return_unit: self.at.unit, async_, directive };
        self.at = outer;
        self.scope.truncate(scope);
        let function = self.a.fun_id(info);
        (self.a.expr(ExprKind::Fun(function)), count)
    }

    /// The statements of a function, a `return` at the end.
    fn body(&mut self) -> Vec<Stmt> {
        let mut body = self.statements(2);
        let last = body.last().map(|last| self.a.sk(*last));
        // Flat statements have no sequence alone either.
        let sequence = body.len() == 1 && matches!(last, Some(StmtKind::Exp(e)) if matches!(self.a.ek(e), ExprKind::Seq(..)));
        if sequence || !matches!(last, Some(StmtKind::If(..) | StmtKind::Return(_) | StmtKind::Exp(_) | StmtKind::Try(_))) || self.once_in(3) {
            // Before `return undefined` alone the emitter's last statement and
            // OCaml's differ (`the_statement_before_a_dropped_return`).
            body.push(self.return_());
        }
        body
    }

    /// A sequence is no value of a `return` once the statements are flat, and a
    /// value that becomes a statement is none that needs parentheses there.
    fn return_(&mut self) -> Stmt {
        let value = loop {
            let value = if self.at.unit { self.expr(2) } else { self.value(2) };
            if !matches!(self.a.ek(value), ExprKind::Seq(..)) {
                break value;
            }
        };
        self.a.stmt(StmtKind::Return(value))
    }

    fn statements(&mut self, most: u32) -> Vec<Stmt> {
        (0..self.below(most + 1)).map(|_| self.stmt()).collect()
    }

    fn list(&mut self, most: u32) -> StmtList {
        let scope = self.scope.len();
        let list = self.statements(most);
        self.scope.truncate(scope);
        self.a.stmt_list(&list)
    }

    /// The list of an `if`: often one the seal decides on.
    fn branch(&mut self) -> StmtList {
        let only = match self.below(8) {
            0 => return self.a.stmt_list(&[]),
            1 => {
                let name = self.global("g");
                StmtKind::Exp(name)
            }
            2 if self.at.function => {
                let undefined = self.undefined(true);
                StmtKind::Return(undefined)
            }
            3 => {
                let list = self.list(1);
                StmtKind::Block(list)
            }
            4 | 5 => {
                let scope = self.scope.len();
                let kind = self.if_();
                self.scope.truncate(scope);
                kind
            }
            _ => return self.list(2),
        };
        let only = self.a.stmt(only);
        self.a.stmt_list(&[only])
    }

    fn if_(&mut self) -> StmtKind {
        let test = self.expr(1);
        self.at.depth += 1;
        let kind = StmtKind::If(test, self.branch(), if self.at.depth < 5 { self.branch() } else { self.a.stmt_list(&[]) });
        self.at.depth -= 1;
        kind
    }

    fn declaration(&mut self) -> StmtKind {
        let function = self.once_in(3) && !self.at.top_block;
        let used_stats = [UsedStats::Used, UsedStats::Used, UsedStats::DeadPure, UsedStats::DeadNonPure][self.below(4) as usize];
        let (value, bound) = if function && used_stats != UsedStats::DeadNonPure {
            let (function, count) = self.function_of(false, 0);
            (Some(function), Bound::Function(count))
        } else if self.once_in(5) {
            (Some(self.undefined(false)), Bound::Value)
        } else if used_stats == UsedStats::DeadNonPure || self.at.top_block {
            (Some(self.expr(2)), Bound::Value)
        } else {
            (Some(self.value(2)), Bound::Value)
        };
        let ident = self.bind(bound);
        let decl = VarDecl { ident, value, property: LetKind::Strict, ident_info: IdentInfo { used_stats } };
        StmtKind::Variable(self.a.var_id(decl))
    }

    fn stmt(&mut self) -> Stmt {
        let outer = self.at;
        self.at.depth += 1;
        let kind = match self.below(if outer.depth > 3 { 9 } else { 20 }) {
            0..=2 => self.declaration(),
            3..=6 => StmtKind::Exp(self.expr(2)),
            7 if outer.function => return self.return_(),
            7 | 8 => StmtKind::Exp(self.leaf()),
            9..=11 => self.if_(),
            12 => {
                self.at.top_block = !outer.function && (outer.top_block || outer.depth == 0);
                StmtKind::Block(self.list(2))
            }
            13 | 14 => self.loop_(),
            15 | 16 => self.switch(),
            17 => {
                let body = self.list(2);
                let scope = self.scope.len();
                let error = self.bind(Bound::Value);
                let error = self.a.ident_id(error);
                let handler = self.list(2);
                self.scope.truncate(scope);
                let finally = if self.once_in(2) { Some(self.list(1)) } else { None };
                StmtKind::Try(self.a.try_id(TryInfo { body, catch: Some((error, handler)), finally }))
            }
            18 => StmtKind::Throw(self.expr(1)),
            _ if outer.loops => StmtKind::Break(None),
            _ => StmtKind::Debugger,
        };
        self.at = outer;
        self.a.stmt(kind)
    }

    fn loop_(&mut self) -> StmtKind {
        self.at.loops = true;
        let form = self.below(3);
        if form == 0 {
            let test = self.expr(1);
            return StmtKind::While(None, test, self.list(2));
        }
        let first = self.leaf();
        let (scope, end) = (self.scope.len(), self.target());
        let ident = self.bind(Bound::Value);
        let ident = self.a.ident_id(ident);
        let body = self.list(2);
        self.scope.truncate(scope);
        if form == 1 {
            return StmtKind::ForOf(self.a.for_of_id(ForOfInfo { label: None, ident, iterable: end, body }));
        }
        let direction = if self.once_in(2) { ForDirection::Upto } else { ForDirection::Downto };
        StmtKind::ForRange(self.a.for_range_id(ForRangeInfo { label: None, init: Some(first), end, ident, direction, body }))
    }

    fn switch(&mut self) -> StmtKind {
        let scrutinee = self.expr(1);
        self.at.loops = false;
        let mut clauses = Vec::new();
        for _ in 0..1 + self.below(3) {
            let body = self.list(2);
            clauses.push(Clause { body, should_break: !self.once_in(3), comment: None, source_loc: None });
        }
        let default = if self.once_in(2) { Some(self.branch()) } else { None };
        if self.once_in(2) {
            let clauses = clauses.into_iter().enumerate().map(|(at, clause)| (at as i32, clause)).collect();
            return StmtKind::IntSwitch(scrutinee, self.a.int_switch_id(IntSwitchInfo { clauses, default }));
        }
        let name = |at: usize| SwitchCaseTag::String(["A", "B", "C"][at].into());
        let clauses = clauses.into_iter().enumerate().map(|(at, clause)| StringClauseInfo { tag_type: name(at), clause }).collect();
        StmtKind::StringSwitch(scrutinee, self.a.string_switch_id(StringSwitchInfo { clauses, default }))
    }
}

/// The builder's text of a random unit and the legacy printer's, after
/// `reformat`.
#[test]
fn random_units_print_as_the_legacy_printer_writes_them() {
    let resolver = ModulePathResolver::from_compile_options(None, None, Some(ModuleFormat::EsModule), None, None, None, false);
    let (mut compared, mut differs) = (0, Vec::new());
    // `reformat` keeps the blank lines before the comment at the end.
    let lines = |text: &str| reformatted(text).map(|text| text.lines().filter(|line| !line.is_empty()).collect::<Vec<_>>().join("\n"));
    for seed in 0..10_000 {
        let mut random = Random::new(seed);
        let statements: Vec<_> = (0..1 + random.below(4)).map(|_| random.stmt()).collect();
        let Random { a, preserve: jsx_preserve, .. } = random;
        let program = JsDepsProgram { program: JsProgram::new_in(statements, vec![], a), modules: vec![], side_effect: None };
        let options = FileOptions { debug: false, jsx_preserve, header: false };
        let (text, _) = built(&program, &resolver, &[], options, None).unwrap();
        let legacy_text = legacy_text(&program, &resolver, &[], options);
        let (written, legacy) = (lines(&text), lines(&legacy_text));
        compared += 1;
        if written.is_err() || written != legacy {
            differs.push((seed, text, legacy_text, written.err().or(legacy.err())));
        }
    }
    differs.sort_by_key(|(_, text, ..)| text.len());
    for (seed, text, legacy, error) in differs.iter().take(3) {
        println!("--- {seed} {error:?}\n{text}\n--- legacy\n{legacy}");
    }
    assert_eq!((differs.len(), compared), (0, 10_000));
}
