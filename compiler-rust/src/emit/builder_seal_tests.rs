//! The decisions of the seal (THREE_TREES 11.4, "T6e: the print forms").
use super::super::builder::tests::{replay::up_to, statements::{substitute, substitute_below}};
use super::super::builder::{Builder, J, List, S, var};
use super::super::builder_copy::{Fresh, Named, Node, Released};
use super::super::builder_file::File;
use super::super::builder_file::tests::{built, legacy_text, reformatted};
use super::super::builder_jsx::Element;
use super::super::builder_program::{Imported, fun};
use super::super::builder_shape::Key;
use super::super::program::FileOptions;
use super::{Task, Unit};
use crate::ident::{Ident, IdentFlags};
use crate::js_ir::arena::*;
use crate::js_ir::op::{BinOp, IdentInfo, MutableFlag, Number, UsedStats};
use crate::js_ir::{CallArity, CallInfo, CallKind, ForDirection, ModuleFormat, ModulePathResolver};
use crate::lambda::SwitchCaseTag;
use crate::lambda::lam_compat::LetKind;
use oxc_allocator::Allocator;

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
    depth: u32,
}

const NAMES: [&str; 5] = ["a", "b", "f", "x", "self"];

impl Random {
    fn new(seed: u64) -> Self {
        let at = At { awaits: true, ..At::default() };
        Random {
            state: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            a: JsArena::default(),
            scope: vec![],
            stamp: 1,
            at,
            preserve: seed % 4 == 0,
        }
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
        let info =
            if full { CallInfo { kind: CallKind::MlCall, arity: CallArity::Full, ..CallInfo::default() } } else { CallInfo::default() };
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

    /// What an assignment writes.
    fn assigned(&mut self, depth: u32) -> Expr {
        let variables: Vec<_> = self.scope.iter().filter(|(_, bound)| *bound == Bound::Value).map(|(id, _)| *id).collect();
        let kind = match self.below(3) {
            0 if !variables.is_empty() => {
                let at = self.below(variables.len() as u32) as usize;
                return self.var(variables[at]);
            }
            1 => ExprKind::ArrayIndex(self.target(), self.expr(depth)),
            _ => {
                let name = self.a.str("field");
                ExprKind::StaticIndex(self.target(), name, FieldPos::new(None))
            }
        };
        self.a.expr(kind)
    }

    /// Whether `e` is under a `Some` that prints as its value and is
    /// something, looking through every one.
    fn is_some_of(&self, mut e: Expr, bad: impl Fn(ExprKind) -> bool) -> bool {
        let mut some = false;
        while let ExprKind::OptionalBlock(inner, true) = self.a.ek(e) {
            (e, some) = (inner, true);
        }
        some && bad(self.a.ek(e))
    }

    /// Whether `e` is an object of at most one field under a `Some`, which the
    /// legacy printer writes as a block ("Accepted departures where OCaml's
    /// program runs").
    fn is_label(&self, e: Expr) -> bool {
        self.is_some_of(e, |kind| matches!(kind, ExprKind::Object(props) if self.a.props(props).len() < 2))
    }

    fn effect_statement(&mut self) -> StmtKind {
        loop {
            let value = self.value(2);
            if !self.is_label(value) {
                return StmtKind::Exp(value);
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
                let props: Vec<_> =
                    values.into_iter().zip(["p", "q"]).map(|(value, name)| (PropName::Lit(self.a.str(name)), value)).collect();
                ExprKind::Object(self.a.prop_list(&props))
            }
            4 => {
                let value = self.value(depth - 1);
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
        let kind = match self.below(20) {
            0..=2 => {
                let op = [BinOp::And, BinOp::Or, BinOp::Bor, BinOp::Bxor, BinOp::Band][self.below(5) as usize];
                ExprKind::Bin(op, self.expr(depth), self.expr(depth))
            }
            3 | 4 => {
                const OPERATORS: [BinOp; 10] = [
                    BinOp::Plus,
                    BinOp::NotEqEq,
                    BinOp::EqEqEq,
                    BinOp::Mul,
                    BinOp::Minus,
                    BinOp::Lsl,
                    BinOp::Asr,
                    BinOp::Lsr,
                    BinOp::Pow,
                    BinOp::Lt,
                ];
                // JavaScript has no `<` after an element, which begins another.
                let op = OPERATORS[self.below(if self.preserve { 9 } else { 10 }) as usize];
                ExprKind::Bin(op, self.expr(depth), self.expr(depth))
            }
            18 => {
                let zero = self.number(0);
                ExprKind::Bin(BinOp::Minus, zero, self.expr(depth))
            }
            19 => {
                let target = self.assigned(depth);
                ExprKind::Bin(BinOp::Eq, target, self.value(depth))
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
        self.at = At { function: true, awaits: async_, unit: self.once_in(3), loops: false, depth: outer.depth + 1 };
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
        let directive = self.once_in(8).then(|| self.a.str("'use x'"));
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
        let sequence = body.len() == 1
            && matches!(last, Some(StmtKind::Exp(e)) if matches!(self.a.ek(e), ExprKind::Seq(..)) || self.is_some_of(e, |kind| matches!(kind, ExprKind::Seq(..))));
        if sequence
            || !matches!(last, Some(StmtKind::If(..) | StmtKind::Return(_) | StmtKind::Exp(_) | StmtKind::Try(_)))
            || self.once_in(3)
        {
            // Before `return undefined` alone the emitter's last statement and
            // OCaml's differ (`the_statement_before_a_dropped_return`).
            body.push(self.return_());
        }
        body
    }

    /// A sequence is no value of a `return` once the statements are flat. An
    /// object under a `Some` there may be a statement.
    fn return_(&mut self) -> Stmt {
        let value = loop {
            let value = self.value(2);
            let refused = matches!(self.a.ek(value), ExprKind::Seq(..)) || self.is_label(value);
            if !refused {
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
        let function = self.once_in(3);
        let used_stats = [UsedStats::Used, UsedStats::Used, UsedStats::DeadPure, UsedStats::DeadNonPure][self.below(4) as usize];
        let (value, bound) = if function && used_stats != UsedStats::DeadNonPure {
            let (function, count) = self.function_of(false, 0);
            (Some(function), Bound::Function(count))
        } else if self.once_in(5) {
            (if self.once_in(2) { Some(self.undefined(false)) } else { None }, Bound::Value)
        } else if used_stats == UsedStats::DeadNonPure {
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
            3..=6 => self.effect_statement(),
            7 if outer.function => return self.return_(),
            7 | 8 => StmtKind::Exp(self.leaf()),
            9..=11 => self.if_(),
            12 => StmtKind::Block(self.list(2)),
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
            let test = if self.once_in(4) { self.number(1) } else { self.expr(1) };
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
    let (mut compared, mut strings, mut differs) = (0, 0, Vec::new());
    // `reformat` keeps the blank lines before the comment at the end.
    let lines = |text: &str| reformatted(text).map(|text| text.lines().filter(|line| !line.is_empty()).collect::<Vec<_>>().join("\n"));
    for seed in 0..10_000 {
        let mut random = Random::new(seed);
        let statements: Vec<_> = (0..1 + random.below(4)).map(|_| random.stmt()).collect();
        let Random { a, preserve: jsx_preserve, .. } = random;
        let program = JsDepsProgram { program: JsProgram::new_in(statements, vec![], a), modules: vec![], side_effect: None };
        let options = FileOptions { debug: false, jsx_preserve, header: false };
        let text = built(&program, &resolver, options);
        let legacy_text = legacy_text(&program, &resolver, &[], options);
        let (written, legacy) = (lines(&text), lines(&legacy_text));
        compared += 1;
        // "Accepted departures where OCaml's program runs", 2: a string under a
        // `Some` that begins a body.
        if text.contains("(\"text\");") && written != legacy {
            strings += 1;
            assert_eq!(written.unwrap().replace("(\"text\");", "\"text\";"), legacy.unwrap());
            continue;
        }
        if written.is_err() || written != legacy {
            differs.push((seed, text, legacy_text, written.err().or(legacy.err())));
        }
    }
    differs.sort_by_key(|(_, text, ..)| text.len());
    for (seed, text, legacy, error) in differs.iter().take(3) {
        println!("--- {seed} {error:?}\n{text}\n--- legacy\n{legacy}");
    }
    assert_eq!((differs.len(), compared), (0, 10_000));
    assert!(strings > 0, "no string begins a body");
    println!("{strings} units with a string that begins a body");
}

/// A unit whose variable `n` is `v<n>`, or an operator from 30 on. The call of
/// information 1 is full; the first parameter of a method is variable 1, or
/// that of its header in the second vector.
struct Names(Vec<String>, Vec<u32>);

impl Names {
    fn new() -> Self {
        let name = |n| match n {
            30 => "delete".to_string(),
            31 => "void".to_string(),
            32 => "window".to_string(),
            n => format!("v{n}"),
        };
        Names((0..100).map(name).collect(), vec![])
    }
}

impl Unit for Names {
    fn name(&self, variable: u32) -> &str {
        self.0.get(variable as usize).map_or("v", |name| name)
    }
    fn label(&self, label: u32) -> &str {
        ["l0", "l1", "l2", "l3"][label as usize]
    }
    fn is_full_call(&self, info: u32) -> bool {
        info == 1
    }
    fn this(&self, header: u32) -> Option<u32> {
        Some(self.1.get(header as usize).copied().unwrap_or(1))
    }
    fn is_cons(&self, _: u32) -> bool {
        false
    }
    fn is_one(&self, _: crate::emit::builder_equal::Shared, left: u32, right: u32) -> bool {
        left == right
    }
}

const PURE_DEAD: u8 = (UsedStats::DeadPure as u8) << 2;
const IMPURE_DEAD: u8 = (UsedStats::DeadNonPure as u8) << 2;
const USED: u8 = (UsedStats::Used as u8) << 2;

/// The variable a substitution replaces.
const LATER: u32 = 40;

type Value = for<'a> fn(&mut Builder<'a>) -> J<'a>;

/// Whether the operand a decision reads is there when its statement is built,
/// or a substitution puts it there after.
#[derive(Clone, Copy, PartialEq)]
enum When {
    Built,
    Substituted,
}

impl When {
    /// The statement `form` makes of `value`.
    fn over<'a>(self, b: &mut Builder<'a>, value: Value, form: impl FnOnce(&mut Builder<'a>, J<'a>) -> S<'a>) -> S<'a> {
        if self == When::Built {
            let value = value(b);
            return form(b, value);
        }
        let hole = b.reference(LATER, 0);
        let mut statement = form(b, hole);
        assert_eq!(substitute_below(b, &mut statement, LATER, &value), 1);
        statement
    }
}

fn list<'a>(b: &mut Builder<'a>, statements: impl IntoIterator<Item = S<'a>>) -> List {
    let mark = b.stage_mark();
    statements.into_iter().for_each(|statement| b.stage(statement));
    b.list(mark)
}

/// `v<n>()`.
fn call<'a>(b: &mut Builder<'a>, n: u32) -> J<'a> {
    let (callee, mark) = (b.reference(n, 0), b.mark());
    b.call(callee, mark, 0, false)
}

/// `v<n>();`.
fn run<'a>(b: &mut Builder<'a>, n: u32) -> S<'a> {
    let value = call(b, n);
    b.exp(value)
}

/// `let v<n> = value;`.
fn let_<'a>(b: &mut Builder<'a>, n: u32, value: J<'a>) -> S<'a> {
    b.declare(n, USED, Some(value))
}

/// A function literal over `body`, its header the next one.
fn function<'a>(b: &mut Builder<'a>, parameters: std::ops::Range<u32>, form: u8, body: impl IntoIterator<Item = S<'a>>) -> J<'a> {
    let body = list(b, body);
    let header = b.literals.len() as u32;
    b.function(header, parameters, form, None, body)
}

/// `let v9 = <a function over body>;`: the last statement of `body` is at the
/// end of a function.
fn within<'a>(b: &mut Builder<'a>, form: u8, body: impl IntoIterator<Item = S<'a>>) -> S<'a> {
    let literal = function(b, 0..0, form, body);
    let_(b, 9, literal)
}

fn return_undefined<'a>(b: &mut Builder<'a>) -> S<'a> {
    let value = b.undefined(false);
    b.return_(value)
}

fn seal<'a>(b: &mut Builder<'a>, statements: impl IntoIterator<Item = S<'a>>) -> String {
    seal_with(b, statements, &Names::new())
}

fn seal_with<'a>(b: &mut Builder<'a>, statements: impl IntoIterator<Item = S<'a>>, names: &Names) -> String {
    let statements = list(b, statements);
    let sealed = b.seal(statements, names).unwrap();
    let (text, _) = b.print(sealed, &File::default(), names.0.iter().map(String::as_str), None, None).unwrap();
    text.trim_end().trim_end_matches("/* No side effect */").trim().split('\n').map(str::trim).collect::<Vec<_>>().join(" ")
}

/// The text of what `unit` builds, its lines in one, is `expected`: with the
/// operand it is decided by from the start, and put there later.
fn prints<const N: usize>(expected: &str, unit: impl for<'a> Fn(&mut Builder<'a>, When) -> [S<'a>; N]) {
    for (when, how) in [(When::Built, "built"), (When::Substituted, "substituted")] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        b.preserve = true;
        let statements = unit(&mut b, when);
        assert_eq!(seal(&mut b, statements), expected, "{how}");
    }
}

/// Lines 1236 to 1254 of `js_dump.ml`.
#[test]
fn an_expression_statement_that_says_nothing_is_not_printed() {
    let values: [(Value, &str); 9] = [
        (|b| b.reference(5, 0), ""),
        (|b| b.named("name", true), ""),
        (|b| b.qualified(3, &crate::js_ir::op::Kind::Ml, Some("make"), Imported { import: 5, member: 0 }, 0), ""),
        (|b| b.string("text", 0), ""),
        (|b| b.json("[1]", 0), ""),
        (
            |b| {
                let mark = b.mark();
                b.template(std::iter::once("text"), mark, 0)
            },
            "",
        ),
        (|b| b.int(7), "7;"),
        (|b| b.undefined(false), "undefined;"),
        (|b| call(b, 5), "v5();"),
    ];
    for (value, text) in values {
        prints(&format!("v1(); {text} v2();").replace("  ", " "), |b, when| {
            [run(b, 1), when.over(b, value, |b, value| b.exp(value)), run(b, 2)]
        });
    }
    // Raw JavaScript: a literal prints its comment.
    for (code, text) in [("12", "v1(); v2();"), ("/* c */ 12", "v1(); /* c */ v2();")] {
        prints(text, |b, _| {
            let raw = b.raw(code, 0, false, 50);
            [run(b, 1), b.exp(raw), run(b, 2)]
        });
    }
}

/// `js_dump.ml:1168`, and `js_pass_flatten_and_mark_dead.ml:191` without a value.
#[test]
fn a_dead_declaration_is_its_value_when_that_has_an_effect() {
    prints("v1(); v2();", |b, when| [run(b, 1), when.over(b, |b| b.int(7), |b, value| b.declare(5, PURE_DEAD, Some(value))), run(b, 2)]);
    prints("v1(); v5(); v2();", |b, when| {
        [run(b, 1), when.over(b, |b| call(b, 5), |b, value| b.declare(6, IMPURE_DEAD, Some(value))), run(b, 2)]
    });
    prints("v1(); v2();", |b, when| {
        [run(b, 1), when.over(b, |b| b.reference(5, 0), |b, value| b.declare(6, IMPURE_DEAD, Some(value))), run(b, 2)]
    });
    prints("v1(); v2();", |b, _| [run(b, 1), b.declare(6, IMPURE_DEAD, None), run(b, 2)]);
    prints("(({ a: __unused0, ...__rest }) => __rest)(v5());", |b, when| {
        [when.over(b, |b| call(b, 5), |b, value| b.rest(6, IMPURE_DEAD, [("a", None)].into_iter(), value))]
    });
    // Raw JavaScript is written as the statement it becomes: a literal is its
    // comment.
    for (code, text) in [("/* c */ 12", "v1(); /* c */ v2();"), ("a + b", "v1(); ((a + b)); v2();")] {
        prints(text, |b, _| {
            let raw = b.raw(code, 0, false, 50);
            [run(b, 1), b.declare(6, IMPURE_DEAD, Some(raw)), run(b, 2)]
        });
    }
    // One that is read stays, with its value: `undefined` is dropped where the
    // lowering builds the declaration (js_stmt_make.ml:67), not here.
    prints("let v5 = undefined; let v6 = 7;", |b, when| {
        [when.over(b, |b| b.undefined(false), |b, value| let_(b, 5, value)), when.over(b, |b| b.int(7), |b, value| let_(b, 6, value))]
    });
}

/// `js_dump.ml:1299` and `1311`.
#[test]
fn a_while_has_a_semicolon_and_no_number_that_is_one() {
    prints("while (true) { v1(); } ;", |b, when| {
        [when.over(
            b,
            |b| b.int(1),
            |b, test| {
                let inner = run(b, 1);
                let body = list(b, [inner]);
                b.while_(None, test, body)
            },
        )]
    });
    prints("l1: while (v5) {} ; v2();", |b, when| {
        [when.over(b, |b| b.reference(5, 0), |b, test| b.while_(Some(1), test, List::EMPTY)), run(b, 2)]
    });
}

/// `js_dump.ml:1262`: the statements of a block stand where it stood, at the
/// top too.
#[test]
fn a_block_in_a_list_is_its_statements() {
    prints("v1(); v2(); v3(); v4();", |b, _| {
        let (two, three) = (run(b, 2), run(b, 3));
        let inner = list(b, [three]);
        let inner = b.block(inner);
        let outer = list(b, [two, inner]);
        [run(b, 1), b.block(outer), run(b, 4)]
    });
    prints("function v9() { v1(); v2(); }", |b, _| {
        let body = [run(b, 1), run(b, 2)];
        let declaration = within(b, fun::RETURN_UNIT, body);
        let body = list(b, [declaration]);
        [b.block(body)]
    });
}

/// `js_dump.ml:1185`: only at the top.
#[test]
fn a_function_at_the_top_is_a_declaration() {
    let two: Value = |b| {
        let body = [run(b, 1), run(b, 2)];
        function(b, 0..0, 0, body)
    };
    prints("function v9() { v1(); v2(); }", |b, when| [when.over(b, two, |b, value| let_(b, 9, value))]);
    // In a block of a statement it is not, nor in a block spliced there.
    for spliced in [false, true] {
        prints("if (v5) { let v9 = () => { v1(); v2(); }; }", |b, when| {
            let mut inner = when.over(b, two, |b, value| let_(b, 9, value));
            if spliced {
                let body = list(b, [inner]);
                inner = b.block(body);
            }
            let (test, then) = (b.reference(5, 0), list(b, [inner]));
            [b.if_(test, then, List::EMPTY)]
        });
    }
    prints("function v9() { let v8 = () => { v1(); v2(); }; v3(); }", |b, when| {
        let body = [when.over(b, two, |b, value| let_(b, 8, value)), run(b, 3)];
        [within(b, 0, body)]
    });
    // A method and its `this` (`js_dump.ml:455`).
    prints("function v9() { let v1 = this; v2(); v1(); }", |b, _| {
        let body = [run(b, 2), run(b, 1)];
        let method = function(b, 1..2, fun::METHOD, body);
        [let_(b, 9, method)]
    });
}

/// `js_dump.ml:1586`: only the last statement of the body as it was given.
#[test]
fn the_last_return_of_a_function_goes_when_it_says_nothing() {
    let undefined: Value = |b| b.undefined(false);
    prints("function v9() { v1(); }", |b, when| {
        let body = [run(b, 1), when.over(b, undefined, |b, value| b.return_(value))];
        [within(b, 0, body)]
    });
    // Of a function that returns the unit value every value goes, but for
    // what it does.
    let values: [(Value, &str); 4] = [
        (|b| b.int(7), ""),
        (|b| call(b, 5), "v5(); "),
        (|b| b.reference(5, 0), ""),
        (
            |b| {
                let (first, second) = (call(b, 5), b.int(7));
                b.seq(first, second)
            },
            "v5(); ",
        ),
    ];
    for (value, text) in values {
        prints(&format!("function v9() {{ v1(); {text}}}"), |b, when| {
            let body = [run(b, 1), when.over(b, value, |b, value| b.return_(value))];
            [within(b, fun::RETURN_UNIT, body)]
        });
    }
    // Not at the end of a list inside, a loop's in particular.
    prints("function v9() { while (v5) { return; } ; }", |b, when| {
        let inner = when.over(b, undefined, |b, value| b.return_(value));
        let (test, body) = (b.reference(5, 0), list(b, [inner]));
        let body = [b.while_(None, test, body)];
        [within(b, 0, body)]
    });
    prints("function v9() { v1(); return 7; }", |b, when| {
        let body = [run(b, 1), when.over(b, |b| b.int(7), |b, value| b.return_(value))];
        [within(b, 0, body)]
    });
}

fn if_else<'a>(b: &mut Builder<'a>, otherwise: impl IntoIterator<Item = S<'a>>) -> S<'a> {
    let then = run(b, 1);
    let (test, then, otherwise) = (b.reference(5, 0), list(b, [then]), list(b, otherwise));
    b.if_(test, then, otherwise)
}

/// `js_dump.ml:1274`, and `1586` for one that only returns `undefined`.
#[test]
fn an_else_is_omitted_an_if_or_a_block() {
    // `else if`, also out of a block; not when a second statement follows.
    for spliced in [false, true] {
        prints("if (v5) { v1(); } else if (v5) { v1(); } else { v2(); }", |b, _| {
            let two = run(b, 2);
            let mut inner = if_else(b, [two]);
            if spliced {
                let body = list(b, [inner]);
                inner = b.block(body);
            }
            [if_else(b, [inner])]
        });
    }
    prints("if (v5) { v1(); } else { if (v5) { v1(); } v2(); }", |b, _| {
        let body = [if_else(b, []), run(b, 2)];
        [if_else(b, body)]
    });
    prints("if (v5) { v1(); }", |b, when| {
        [when.over(
            b,
            |b| b.reference(6, 0),
            |b, value| {
                let name = b.exp(value);
                if_else(b, [name])
            },
        )]
    });
    prints("if (v5) { v1(); }", |b, _| {
        let empty = b.block(List::EMPTY);
        [if_else(b, [empty])]
    });
    let undefined: Value = |b| b.undefined(false);
    prints("function v9() { v2(); if (v5) { v1(); } }", |b, when| {
        let body = [
            run(b, 2),
            when.over(b, undefined, |b, value| {
                let nothing = b.return_(value);
                if_else(b, [nothing])
            }),
        ];
        [within(b, 0, body)]
    });
    // Before another statement, and in the body of a loop at the end, it stays.
    prints("function v9() { if (v5) { v1(); } else { return; } v2(); }", |b, when| {
        let body = [
            when.over(b, undefined, |b, value| {
                let nothing = b.return_(value);
                if_else(b, [nothing])
            }),
            run(b, 2),
        ];
        [within(b, 0, body)]
    });
    prints("function v9() { while (v5) { if (v5) { v1(); } else { return; } } ; }", |b, when| {
        let inner = when.over(b, undefined, |b, value| {
            let nothing = b.return_(value);
            if_else(b, [nothing])
        });
        let (test, body) = (b.reference(5, 0), list(b, [inner]));
        let body = [b.while_(None, test, body)];
        [within(b, 0, body)]
    });
}

/// `js_dump.ml:1603`: OCaml prints `[s; return undefined]` as `s` that is not
/// the last statement.
#[test]
fn the_statement_before_a_dropped_return_is_not_the_last() {
    prints("function v9() { if (v5) { v1(); } else { return; } }", |b, _| {
        let inner = return_undefined(b);
        let body = [if_else(b, [inner]), return_undefined(b)];
        [within(b, 0, body)]
    });
}

/// The last statement of a block at the end of a function is not the function's
/// last: `function_body` prints the block as any statement (`js_dump.ml:1603`).
#[test]
fn the_last_statement_of_a_block_is_not_that_of_the_function() {
    prints("function v9() { v1(); if (v5) { v1(); } else { return; } }", |b, when| {
        let inner = when.over(
            b,
            |b| b.undefined(false),
            |b, value| {
                let nothing = b.return_(value);
                if_else(b, [nothing])
            },
        );
        let body = [run(b, 1), inner];
        let body = list(b, body);
        let body = [b.block(body)];
        [within(b, 0, body)]
    });
    prints("function v9() { v1(); return; }", |b, _| {
        let body = [run(b, 1), return_undefined(b)];
        let body = list(b, body);
        let body = [b.block(body)];
        [within(b, 0, body)]
    });
}

/// `js_dump.ml:384`: a function that only calls another one.
#[test]
fn a_function_that_only_calls_another_is_that_one() {
    /// `(v1, v2) => callee(v1, v2)`, of the first two in `arguments`.
    fn forwards<'a>(b: &mut Builder<'a>, callee: J<'a>, arguments: [u32; 2], info: u32, form: u8, directive: Option<&str>) -> J<'a> {
        let mark = b.mark();
        for variable in arguments {
            let argument = b.reference(variable, 0);
            b.push(argument);
        }
        let value = b.call(callee, mark, info, false);
        let body = b.return_(value);
        let body = list(b, [body]);
        let header = b.literals.len() as u32;
        b.function(header, 1..3, form, directive, body)
    }
    let callees: [(Value, &str); 6] = [
        (|b| b.reference(5, 0), "let v9 = v5;"),
        (|b| b.qualified(3, &crate::js_ir::op::Kind::Ml, Some("make"), Imported { import: 5, member: 0 }, 0), "let v9 = v3.make;"),
        // One that is assigned after its declaration too (`js_dump.ml:384`
        // does not ask); no parameter, and nothing that is no name.
        (|b| b.reference(5, var::ASSIGNED), "let v9 = v5;"),
        (|b| b.reference(1, 0), "function v9(v1, v2) { return v1(v1, v2); }"),
        (|b| b.named("name", true), "function v9(v1, v2) { return name(v1, v2); }"),
        (|b| call(b, 5), "function v9(v1, v2) { return v5()(v1, v2); }"),
    ];
    for (callee, text) in callees {
        prints(text, |b, _| {
            let callee = callee(b);
            let literal = forwards(b, callee, [1, 2], 1, 0, None);
            [let_(b, 9, literal)]
        });
    }
    let others = [
        ([2, 1], 1, 0, None, "function v9(v1, v2) { return v5(v2, v1); }"),
        ([1, 2], 0, 0, None, "function v9(v1, v2) { return v5(v1, v2); }"),
        ([1, 2], 1, fun::ASYNC, None, "async function v9(v1, v2) { return v5(v1, v2); }"),
        ([1, 2], 1, 0, Some("'use x'"), "function v9(v1, v2) { \"use x\"; return v5(v1, v2); }"),
    ];
    for (arguments, info, form, directive, text) in others {
        prints(text, |b, _| {
            let callee = b.reference(5, 0);
            let literal = forwards(b, callee, arguments, info, form, directive);
            [let_(b, 9, literal)]
        });
    }
    // As an operand, and the callee or an argument put there later.
    prints("v6(v5);", |b, when| {
        let body = when.over(
            b,
            |b| b.reference(5, 0),
            |b, callee| {
                let mark = b.mark();
                let argument = b.reference(1, 0);
                b.push(argument);
                let value = b.call(callee, mark, 1, false);
                b.return_(value)
            },
        );
        let literal = function(b, 1..2, 0, [body]);
        let (callee, mark) = (b.reference(6, 0), b.mark());
        b.push(literal);
        let value = b.call(callee, mark, 0, false);
        [b.exp(value)]
    });
    prints("let v9 = v5;", |b, when| {
        let body = when.over(
            b,
            |b| b.reference(1, 0),
            |b, argument| {
                let (callee, mark) = (b.reference(5, 0), b.mark());
                b.push(argument);
                let value = b.call(callee, mark, 1, false);
                b.return_(value)
            },
        );
        let literal = function(b, 1..2, 0, [body]);
        [let_(b, 9, literal)]
    });
    // Without parameters; not with the unit value, which is an argument that is
    // not printed.
    for (unit, text) in [(false, "let v9 = v5;"), (true, "function v9() { return v5(); }")] {
        prints(text, |b, _| {
            let (callee, mark) = (b.reference(5, 0), b.mark());
            if unit {
                let unit = b.undefined(true);
                b.push(unit);
            }
            let value = b.call(callee, mark, 1, false);
            let body = b.return_(value);
            [within(b, 0, [body])]
        });
    }
    // First the reduction, then the form of the body: the function around
    // this one returns the callee.
    prints("v6(() => v5);", |b, _| {
        let value = call_with(b, 5, 1);
        let body = b.return_(value);
        let inner = function(b, 1..2, 0, [body]);
        let body = b.return_(inner);
        let outer = function(b, 0..0, 0, [body]);
        let (callee, mark) = (b.reference(6, 0), b.mark());
        b.push(outer);
        let value = b.call(callee, mark, 0, false);
        [b.exp(value)]
    });
}

/// `v<n>(v1)`, of the information `info`.
fn call_with<'a>(b: &mut Builder<'a>, n: u32, info: u32) -> J<'a> {
    let (callee, mark) = (b.reference(n, 0), b.mark());
    let argument = b.reference(1, 0);
    b.push(argument);
    b.call(callee, mark, info, false)
}

/// `js_dump.ml:468`.
#[test]
fn the_body_of_an_arrow_is_a_value_nothing_or_a_block() {
    let object: Value = |b| {
        let mark = b.mark();
        let value = b.int(7);
        b.push(value);
        b.object(mark, [Key::Name(0)].into_iter(), |_| "a", 0)
    };
    let values: [(Value, &str); 4] =
        [(|b| b.int(7), "7"), (object, "({ a: 7 })"), (|b| b.undefined(false), "{}"), (|b| function(b, 0..0, 0, []), "(() => {})")];
    for (value, text) in values {
        prints(&format!("v6(() => {text});"), |b, when| {
            let body = when.over(b, value, |b, value| b.return_(value));
            let literal = function(b, 0..0, 0, [body]);
            [call_of(b, literal)]
        });
    }
    // A statement alone is a value too. A block of what is not printed is a
    // block: the decision is taken before the statements are.
    prints("v6(() => v5());", |b, _| {
        let body = run(b, 5);
        let literal = function(b, 0..0, 0, [body]);
        [call_of(b, literal)]
    });
    prints("v6(() => {});", |b, _| {
        let value = b.int(7);
        let body = b.declare(5, PURE_DEAD, Some(value));
        let literal = function(b, 0..0, 0, [body]);
        [call_of(b, literal)]
    });
    // The directive is there with a value, and gone with `undefined` alone.
    for (nothing, text) in [(false, "{ \"use x\"; return 7; }"), (true, "{}")] {
        prints(&format!("v6(() => {text});"), |b, _| {
            let value = if nothing { b.undefined(false) } else { b.int(7) };
            let body = b.return_(value);
            let body = list(b, [body]);
            let literal = b.function(0, 0..0, 0, Some("'use x'"), body);
            [call_of(b, literal)]
        });
    }
    // A directive that is no string of its own.
    prints("v6(() => { \"use strict\"; return 7; });", |b, _| {
        let value = b.int(7);
        let body = b.return_(value);
        let body = list(b, [body]);
        let literal = b.function(0, 0..0, 0, Some("\"use strict\""), body);
        [call_of(b, literal)]
    });
}

/// A directive that is no string is a statement, whose text is nobody's string:
/// in an arrow and in a declaration.
#[test]
fn a_directive_that_is_no_string_is_a_statement() {
    prints("v6(() => { use strict; return 7; });", |b, _| {
        let literal = bare_directive(b);
        [call_of(b, literal)]
    });
    prints("function v9() { use strict; return 7; }", |b, _| {
        let literal = bare_directive(b);
        [let_(b, 9, literal)]
    });
}

/// `() => 7` with the directive `use strict`, without quotes.
fn bare_directive<'a>(b: &mut Builder<'a>) -> J<'a> {
    let value = b.int(7);
    let body = b.return_(value);
    let body = list(b, [body]);
    let header = b.literals.len() as u32;
    b.function(header, 0..0, 0, Some("use strict"), body)
}

/// `js_dump.ml:1254`: a function that is a statement stands in parentheses; not
/// one under a `Some`, which JavaScript reads without them too.
#[test]
fn a_function_that_is_a_statement_stands_in_parentheses() {
    let arrow: Value = |b| {
        let body = run(b, 1);
        function(b, 0..0, 0, [body])
    };
    prints("(() => v1());", |b, when| [when.over(b, arrow, |b, value| b.exp(value))]);
    // As the value of a unit function, and of a declaration nobody reads.
    prints("function v9() { v2(); (() => v1()); }", |b, when| {
        let body = [run(b, 2), when.over(b, arrow, |b, value| b.return_(value))];
        [within(b, fun::RETURN_UNIT, body)]
    });
    prints("(() => v1());", |b, when| [when.over(b, arrow, |b, value| b.declare(5, IMPURE_DEAD, Some(value)))]);
    // A method under a `Some` too: OCaml writes `function () {...};`, a
    // declaration without a name.
    for some in [false, true] {
        prints("(function() { let v1 = this; v2(); v1(); });", |b, when| {
            let method: Value = |b| {
                let body = [run(b, 2), run(b, 1)];
                function(b, 1..2, fun::METHOD, body)
            };
            [when.over(b, method, |b, value| {
                let value = if some { b.optional(value, None) } else { value };
                b.exp(value)
            })]
        });
    }
    prints("() => v1();", |b, when| {
        [when.over(b, arrow, |b, value| {
            let some = b.optional(value, None);
            b.exp(some)
        })]
    });
}

/// `js_dump.ml:779`: `0 - x` is `-x`, whichever of the two came last.
#[test]
fn zero_minus_a_value_is_its_negation() {
    let zeros: [(Value, &str); 4] = [
        (|b| b.int(0), "- v5();"),
        (|b| b.number(&Number::float("0.")), "- v5();"),
        (|b| b.number(&Number::float("0.0")), "0 - v5();"),
        (|b| b.int(1), "1 - v5();"),
    ];
    for (zero, text) in zeros {
        prints(&text.replace("- v5();", if text.starts_with('-') { "-v5();" } else { "- v5();" }), |b, when| {
            [when.over(b, zero, |b, zero| {
                let value = call(b, 5);
                let value = b.bin(BinOp::Minus, zero, value);
                b.exp(value)
            })]
        });
    }
    prints("-(v1() + v2());", |b, when| {
        let sum: Value = |b| {
            let (l, r) = (call(b, 1), call(b, 2));
            b.bin(BinOp::Plus, l, r)
        };
        [when.over(b, sum, |b, sum| {
            let zero = b.int(0);
            let value = b.bin(BinOp::Minus, zero, sum);
            b.exp(value)
        })]
    });
    prints("v5() - 0;", |b, when| {
        [when.over(
            b,
            |b| b.int(0),
            |b, zero| {
                let value = call(b, 5);
                let value = b.bin(BinOp::Minus, value, zero);
                b.exp(value)
            },
        )]
    });
}

/// "Forms where OCaml's program does not run", 8: a power below a prefix
/// operator, and a prefix operator OCaml has no level for on the left of one.
/// `reformat` reads the text: it is JavaScript. The rest is OCaml's text.
#[test]
fn a_power_and_a_prefix_operator_stand_apart() {
    fn power<'a>(b: &mut Builder<'a>, left: J<'a>) -> J<'a> {
        let two = call(b, 2);
        b.bin(BinOp::Pow, left, two)
    }
    let one: Value = |b| {
        let left = call(b, 1);
        power(b, left)
    };
    type Around = for<'a> fn(&mut Builder<'a>, J<'a>) -> J<'a>;
    let over: [(Around, &str); 6] = [
        (|b, x| b.not(x), "!(v1() ** v2());"),
        (|b, x| b.bnot(x), "~(v1() ** v2());"),
        (|b, x| b.typeof_(x), "typeof (v1() ** v2());"),
        (|b, x| b.await_(x), "await (v1() ** v2());"),
        (
            |b, x| {
                let zero = b.number(&Number::float("0."));
                b.bin(BinOp::Minus, zero, x)
            },
            "-(v1() ** v2());",
        ),
        (|b, x| call_operator(b, x), "delete (v1() ** v2());"),
    ];
    for (around, text) in over {
        prints(text, |b, when| {
            [when.over(b, one, |b, value| {
                let value = around(b, value);
                b.exp(value)
            })]
        });
        assert!(reformatted(text).is_ok(), "{text}");
    }
    let left: [(Value, &str); 8] = [
        (
            |b| {
                let x = call(b, 1);
                b.not(x)
            },
            "(!v1()) ** v2();",
        ),
        (
            |b| {
                let x = call(b, 1);
                b.bnot(x)
            },
            "(~v1()) ** v2();",
        ),
        (
            |b| {
                let x = call(b, 1);
                b.typeof_(x)
            },
            "(typeof v1()) ** v2();",
        ),
        (
            |b| {
                let x = call(b, 1);
                b.await_(x)
            },
            "(await v1()) ** v2();",
        ),
        (
            |b| {
                let x = call(b, 1);
                call_operator(b, x)
            },
            "(delete v1()) ** v2();",
        ),
        (|b| b.int(-2), "(-2) ** v2();"),
        (|b| b.number(&Number::float("-2.5")), "(-2.5) ** v2();"),
        (
            |b| {
                let (zero, x) = (b.int(0), call(b, 1));
                b.bin(BinOp::Minus, zero, x)
            },
            "(-v1()) ** v2();",
        ),
    ];
    for (value, text) in left {
        prints(text, |b, when| {
            [when.over(b, value, |b, value| {
                let value = power(b, value);
                b.exp(value)
            })]
        });
        assert!(reformatted(text).is_ok(), "{text}");
    }
    // The zero that makes the left operand a negation comes last.
    prints("(-v1()) ** v2();", |b, when| {
        [when.over(
            b,
            |b| b.int(0),
            |b, zero| {
                let x = call(b, 1);
                let value = b.bin(BinOp::Minus, zero, x);
                let value = power(b, value);
                b.exp(value)
            },
        )]
    });
    prints("v1() ** v3() ** v2();", |b, when| {
        let right: Value = |b| {
            let left = call(b, 3);
            power(b, left)
        };
        [when.over(b, right, |b, right| {
            let left = call(b, 1);
            let value = b.bin(BinOp::Pow, left, right);
            b.exp(value)
        })]
    });
}

/// `delete(value)`, which is the operator.
fn call_operator<'a>(b: &mut Builder<'a>, value: J<'a>) -> J<'a> {
    let (callee, mark) = (b.reference(30, var::GLOBAL | var::OPERATOR), b.mark());
    b.push(value);
    b.call(callee, mark, 0, false)
}

/// `js_dump.ml:811`: one test, whichever part completes it; of two variables, or
/// of the parts OCaml has in two nodes, it is two.
#[test]
fn two_strict_tests_of_a_name_are_one_loose_test() {
    fn test<'a>(b: &mut Builder<'a>, left: J<'a>, right: J<'a>) -> J<'a> {
        b.bin(BinOp::EqEqEq, left, right)
    }
    let is_null: Value = |b| {
        let (x, null) = (b.reference(5, 0), b.null());
        test(b, x, null)
    };
    let is_undefined: Value = |b| {
        let (x, undefined) = (b.reference(5, 0), b.undefined(false));
        test(b, x, undefined)
    };
    // Each of the four operands, and each of the two tests.
    prints("v5 == null;", |b, when| {
        [when.over(
            b,
            |b| b.reference(5, 0),
            |b, x| {
                let null = b.null();
                let (left, right) = (test(b, x, null), is_undefined(b));
                let value = b.bin(BinOp::Or, left, right);
                b.exp(value)
            },
        )]
    });
    prints("v5 == null;", |b, when| {
        [when.over(
            b,
            |b| b.null(),
            |b, null| {
                let x = b.reference(5, 0);
                let (right, left) = (test(b, x, null), is_undefined(b));
                let value = b.bin(BinOp::Or, left, right);
                b.exp(value)
            },
        )]
    });
    prints("v5 == null;", |b, when| {
        [when.over(b, is_undefined, |b, right| {
            let left = is_null(b);
            let value = b.bin(BinOp::Or, left, right);
            b.exp(value)
        })]
    });
    prints("v5 == null;", |b, when| {
        [when.over(b, is_null, |b, left| {
            let right = is_undefined(b);
            let value = b.bin(BinOp::Or, left, right);
            b.exp(value)
        })]
    });
    // Both at once is another test. As the right side of a chain it is asked
    // for a pair, which would refuse two targets that are no names.
    prints("v5 === null && v5 === undefined;", |b, when| {
        [when.over(b, is_undefined, |b, right| {
            let left = is_null(b);
            let value = b.bin(BinOp::And, left, right);
            b.exp(value)
        })]
    });
    prints("v1() && v2() === null && v3() === undefined;", |b, when| {
        [when.over(
            b,
            |b| call(b, 3),
            |b, target| {
                let undefined = b.undefined(false);
                let right = test(b, target, undefined);
                let (target, null) = (call(b, 2), b.null());
                let left = test(b, target, null);
                let right = b.bin(BinOp::And, left, right);
                let first = call(b, 1);
                let value = b.bin(BinOp::And, first, right);
                b.exp(value)
            },
        )]
    });
    // Two references until then: both are replaced, and one alone.
    for (uses, text) in [(2, "v5 == null;"), (1, "v40 === null || v5 === undefined;")] {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let (x, null) = (b.reference(LATER, 0), b.null());
        let left = test(&mut b, x, null);
        let (x, undefined) = (b.reference(LATER, 0), b.undefined(false));
        let right = test(&mut b, x, undefined);
        let value = b.bin(BinOp::Or, left, right);
        let mut statement = b.exp(value);
        assert_eq!(substitute(&mut b, &mut statement, LATER, uses, |b| b.reference(5, 0)), uses);
        assert_eq!(seal(&mut b, [statement]), text);
    }
    // As an operand of a chain, on either side.
    prints("v1() || v5 == null || v2();", |b, when| {
        [when.over(b, is_undefined, |b, right| {
            let (one, left) = (call(b, 1), is_null(b));
            let pair = b.bin(BinOp::Or, left, right);
            let two = call(b, 2);
            let rest = b.bin(BinOp::Or, pair, two);
            let value = b.bin(BinOp::Or, one, rest);
            b.exp(value)
        })]
    });
    // `x === null || (x === undefined || v1())` holds no such pair.
    prints("v5 === null || v5 === undefined || v1();", |b, when| {
        [when.over(b, is_undefined, |b, second| {
            let (first, one) = (is_null(b), call(b, 1));
            let rest = b.bin(BinOp::Or, second, one);
            let value = b.bin(BinOp::Or, first, rest);
            b.exp(value)
        })]
    });
    // Of two names.
    prints("v5 === null || v6 === undefined;", |b, when| {
        [when.over(b, is_null, |b, left| {
            let (other, undefined) = (b.reference(6, 0), b.undefined(false));
            let right = test(b, other, undefined);
            let value = b.bin(BinOp::Or, left, right);
            b.exp(value)
        })]
    });
}

/// The parts of the nodes nothing is decided about are visited: the index an
/// assignment writes at, the values of a tagged template.
#[test]
fn what_an_assignment_and_a_tagged_template_hold_is_sealed() {
    let chained: Value = |b| chain(b, BinOp::Bor);
    prints("v5[v2() | v3() | v4()] = 7;", |b, when| {
        [when.over(b, chained, |b, index| {
            let object = b.reference(5, 0);
            let (target, value) = (b.index(object, index), b.int(7));
            let value = b.bin(BinOp::Eq, target, value);
            b.exp(value)
        })]
    });
    prints("v5`a${v2() | v3() | v4()}b`;", |b, when| {
        [when.over(b, chained, |b, value| {
            let (tag, mark) = (b.reference(5, 0), b.mark());
            b.push(value);
            let value = b.tagged(tag, ["a", "b"].into_iter(), mark, 0);
            b.exp(value)
        })]
    });
}

/// `v6(value);`.
fn call_of<'a>(b: &mut Builder<'a>, value: J<'a>) -> S<'a> {
    let (callee, mark) = (b.reference(6, 0), b.mark());
    b.push(value);
    let value = b.call(callee, mark, 0, false);
    b.exp(value)
}

/// `v2() op (v3() op v4())`.
fn chain<'a>(b: &mut Builder<'a>, op: BinOp) -> J<'a> {
    let (two, three, four) = (call(b, 2), call(b, 3), call(b, 4));
    let inner = b.bin(op, three, four);
    b.bin(op, two, inner)
}

/// `js_op_util.ml:31` and `js_dump.ml:598`: chains and sequences however they
/// nest, and two operators that do not mix.
#[test]
fn chains_and_sequences_are_flat() {
    for (op, sign) in [(BinOp::And, "&&"), (BinOp::Or, "||"), (BinOp::Bor, "|"), (BinOp::Bxor, "^"), (BinOp::Band, "&")] {
        let inner: Value = match op {
            BinOp::And => |b| chain(b, BinOp::And),
            BinOp::Or => |b| chain(b, BinOp::Or),
            BinOp::Bor => |b| chain(b, BinOp::Bor),
            BinOp::Bxor => |b| chain(b, BinOp::Bxor),
            _ => |b| chain(b, BinOp::Band),
        };
        prints(&format!("v1() {sign} v2() {sign} v3() {sign} v4();"), |b, when| {
            [when.over(b, inner, |b, inner| {
                let one = call(b, 1);
                let value = b.bin(op, one, inner);
                b.exp(value)
            })]
        });
        prints(&format!("v2() {sign} v3() {sign} v4() {sign} v1();"), |b, when| {
            [when.over(b, inner, |b, inner| {
                let one = call(b, 1);
                let value = b.bin(op, inner, one);
                b.exp(value)
            })]
        });
    }
    // Neither chain nests before the one is put in the other.
    prints("v1() | v2() | v3();", |b, when| {
        [when.over(
            b,
            |b| {
                let (l, r) = (call(b, 2), call(b, 3));
                b.bin(BinOp::Bor, l, r)
            },
            |b, inner| {
                assert!(!inner.row.has(super::flag::SEAL));
                let one = call(b, 1);
                let value = b.bin(BinOp::Bor, one, inner);
                b.exp(value)
            },
        )]
    });
    prints("v1() && (v2() || v3());", |b, when| {
        [when.over(
            b,
            |b| {
                let (l, r) = (call(b, 2), call(b, 3));
                b.bin(BinOp::Or, l, r)
            },
            |b, inner| {
                let one = call(b, 1);
                let value = b.bin(BinOp::And, one, inner);
                b.exp(value)
            },
        )]
    });
    // Under a `Some` that prints as its value.
    prints("v1() | v2() | v3();", |b, when| {
        [when.over(
            b,
            |b| {
                let (l, r) = (call(b, 2), call(b, 3));
                let value = b.bin(BinOp::Bor, l, r);
                b.optional(value, None)
            },
            |b, inner| {
                let one = call(b, 1);
                let value = b.bin(BinOp::Bor, one, inner);
                b.exp(value)
            },
        )]
    });
    // `v1() | ((v2() | v3()) | v4())`: the first turn makes `v1() | (v2() |
    // v3())`, which is turned in its turn.
    prints("v1() | v2() | v3() | v4();", |b, when| {
        let left: Value = |b| {
            let (two, three, four) = (call(b, 2), call(b, 3), call(b, 4));
            let inner = b.bin(BinOp::Bor, two, three);
            b.bin(BinOp::Bor, inner, four)
        };
        [when.over(b, left, |b, inner| {
            let one = call(b, 1);
            let value = b.bin(BinOp::Bor, one, inner);
            b.exp(value)
        })]
    });
    let pair: Value = |b| {
        let (l, r) = (call(b, 2), call(b, 3));
        b.seq(l, r)
    };
    prints("v1(), v2(), v3();", |b, when| {
        [when.over(b, pair, |b, inner| {
            let one = call(b, 1);
            let value = b.seq(one, inner);
            b.exp(value)
        })]
    });
    prints("v2(), v3(), v1();", |b, when| {
        [when.over(b, pair, |b, inner| {
            let one = call(b, 1);
            let value = b.seq(inner, one);
            b.exp(value)
        })]
    });
}

/// `oxc_codegen` writes a chain of `&&` that nests right, and a sequence of
/// sequences, without parentheses too, but one call deeper for each operand; a
/// chain that nests left is a loop there, and one list. On a stack of 256 kB.
#[test]
fn a_long_chain_is_printed_without_recursion() {
    let run = || {
        for (name, sign) in [("chains nested right", " && "), ("sequences nested right", ", "), ("sequences nested left", ", ")] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            let unit = shape(&mut b, name, 10_000);
            let statement = b.take(unit, 0);
            let text = seal(&mut b, [statement]);
            assert_eq!(text.matches(sign).count(), 10_000, "{name}");
            assert!(!text.contains("(v"), "{name}");
        }
    };
    std::thread::Builder::new().stack_size(256 << 10).spawn(run).unwrap().join().unwrap();
}

/// `js_dump.ml:631`: OCaml writes the call, and `delete(x)` is the operator.
#[test]
fn a_call_of_an_operator_is_the_operator() {
    let operators: [(Value, &str); 4] = [
        (|b| b.reference(30, var::GLOBAL | var::OPERATOR), "delete"),
        (|b| b.reference(31, var::GLOBAL | var::OPERATOR), "void"),
        (|b| b.named("typeof", true), "typeof"),
        (|b| b.named("await", true), "await"),
    ];
    for (operator, name) in operators {
        for (count, text) in [(0, "()"), (1, " v1()"), (2, " (v1(), v2())")] {
            prints(&format!("{name}{text};").replace("await()", "await ()").replace("await ()", "await()"), |b, when| {
                [when.over(b, operator, |b, callee| {
                    let operands: Vec<_> = (1..=count).map(|n| call(b, n)).collect();
                    let mark = b.mark();
                    operands.into_iter().for_each(|operand| b.push(operand));
                    let value = b.call(callee, mark, 0, false);
                    b.exp(value)
                })]
            });
        }
    }
}

/// `js_pass_external_shadow.ml:29`: a member read to every decision.
#[test]
fn a_hidden_global_is_a_member_of_global_this() {
    fn hidden<'a>(b: &mut Builder<'a>, statement: S<'a>) -> S<'a> {
        assert!(b.below(&statement, super::flag::HAS_GLOBAL, |_| true) > 0);
        statement
    }
    let window: Value = |b| b.reference(32, var::GLOBAL);
    prints("globalThis.window; v6(globalThis.window);", |b, when| {
        let (first, second) = (when.over(b, window, |b, value| b.exp(value)), when.over(b, window, call_of));
        [hidden(b, first), hidden(b, second)]
    });
    prints("function v9(v1) { return globalThis.window(v1); }", |b, _| {
        let (callee, mark, argument) = (window(b), b.mark(), b.reference(1, 0));
        b.push(argument);
        let value = b.call(callee, mark, 1, false);
        let body = b.return_(value);
        let body = hidden(b, body);
        let literal = function(b, 1..2, 0, [body]);
        [let_(b, 9, literal)]
    });
}

/// The lowering assigns to variables of its own: a global it wrote to would
/// need the member as the target.
#[test]
#[should_panic(expected = "an assignment to a JavaScript global")]
fn a_hidden_global_is_not_assigned_to() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let (target, value) = (b.reference(32, var::GLOBAL), b.int(7));
    let value = b.bin(BinOp::Eq, target, value);
    let statement = b.exp(value);
    b.below(&statement, super::flag::HAS_GLOBAL, |_| true);
    seal(&mut b, [statement]);
}

/// `jsx("p", {children: value})`.
fn element<'a>(b: &mut Builder<'a>, child: J<'a>) -> J<'a> {
    let (tag, callee, mark) = (b.string("p", 0), b.named("jsx", false), b.mark());
    b.push(tag);
    b.push(child);
    let shape = Element { children: Some(1), spread: false, key: false, multi: false, fragment: false };
    b.jsx(callee, mark, shape, std::iter::empty(), |_| "", 0)
}

/// `js_dump.ml:192`: an element among children has no braces, whatever put it
/// there; each stands a level deeper than the one around it.
#[test]
fn an_element_stands_in_an_element() {
    for when in [When::Built, When::Substituted] {
        for some in [false, true] {
            let allocator = Allocator::default();
            let mut b = Builder::new(&allocator);
            b.preserve = true;
            let inner: Value = |b| {
                let one = b.int(1);
                element(b, one)
            };
            let returned = when.over(&mut b, inner, |b, inner| {
                let inner = if some { b.optional(inner, None) } else { inner };
                let value = element(b, inner);
                b.return_(value)
            });
            let first = run(&mut b, 1);
            let literal = function(&mut b, 0..0, 0, [first, returned]);
            let declared = let_(&mut b, 9, literal);
            let names = Names::new();
            let statements = list(&mut b, [declared]);
            let sealed = b.seal(statements, &names).unwrap();
            let (text, _) = b.print(sealed, &File::default(), names.0.iter().map(String::as_str), None, None).unwrap();
            assert!(text.contains("  return <p>\n    <p>\n      {1}\n    </p>\n  </p>;\n"), "{text}");
        }
    }
}

#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Task<'_, '_>>(), 16);
    assert_eq!(std::mem::size_of::<Released>(), 12);
    assert_eq!(std::mem::size_of::<Node<'_, '_>>(), 16);
}

/// Fresh variables from 50 on, labels and headers after those of the unit.
#[derive(Default)]
struct Counter {
    variables: Vec<u32>,
    labels: Vec<u32>,
    headers: u32,
    /// Each reference of the copy with its node; its place here is its site.
    sites: Vec<(Named, u32)>,
    wrapped: u32,
    counters: Vec<u32>,
    /// The copied literals that are open.
    open: Vec<u32>,
    /// Per fresh variable and per site the literal it was told in.
    bound_in: Vec<Option<u32>>,
    sites_in: Vec<(Named, Option<u32>)>,
}

impl Fresh for Counter {
    fn enter(&mut self, header: u32) {
        self.open.push(header);
    }
    fn leave(&mut self) {
        self.open.pop().expect("an open literal");
    }
    fn site(&mut self, named: Named, id: u32) -> u32 {
        self.sites.push((named, id));
        self.sites_in.push((named, self.open.last().copied()));
        self.sites.len() as u32 - 1
    }
    fn wrapped(&mut self) {
        self.wrapped += 1;
    }
    fn counter(&mut self, variable: u32) {
        self.counters.push(variable);
    }
    fn variable(&mut self, source: u32) -> u32 {
        self.variables.push(source);
        self.bound_in.push(self.open.last().copied());
        49 + self.variables.len() as u32
    }
    fn label(&mut self, source: u32) -> u32 {
        self.labels.push(source);
        1 + self.labels.len() as u32
    }
    fn this(&self, _: u32) -> Option<u32> {
        Some(1)
    }
    fn function(&mut self, _: u32, this: Option<u32>) -> u32 {
        assert!(this.is_none_or(|this| this >= 50));
        self.headers += 1;
        self.open.push(self.headers - 1);
        self.headers - 1
    }
}

/// Every binder, label and header of a copy is its own; a reference to what
/// the tree does not bind is the original's, and the original stays whole.
#[test]
fn a_copy_binds_its_own_variables() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let argument = b.reference(1, 0);
    let (callee, mark) = (b.reference(6, 0), b.mark());
    b.push(argument);
    let value = b.call(callee, mark, 0, false);
    let inner = let_(&mut b, 7, value);
    let read = b.reference(7, 0);
    let returned = b.return_(read);
    let method = function(&mut b, 1..3, fun::METHOD, [inner, returned]);
    let first = let_(&mut b, 9, method);
    let (alias, end) = (b.reference(9, 0), b.reference(6, 0));
    let second = let_(&mut b, 8, alias);
    let exit = b.break_(Some(0));
    let init = b.int(0);
    let body = list(&mut b, [exit]);
    let end = b.length(end);
    let third = b.for_range(Some(0), 5, Some(init), up_to(end), body);
    let unit = list(&mut b, [first, second, third]);
    let mut fresh = Counter { headers: b.literals.len() as u32, ..Default::default() };
    let copy = b.copy_list(unit, &mut fresh);
    // The last statement first, a node before its parts.
    assert_eq!(fresh.variables, [5, 90, 8, 9, 1, 2, 7]);
    assert_eq!(fresh.labels, [0]);
    let text = |b: &mut Builder<'_>, list: List| {
        let statements: Vec<_> = (0..list.len()).map(|at| b.take(list, at)).collect();
        // The literal of the copy is the second.
        seal_with(b, statements, &Names(Names::new().0, vec![1, 54]))
    };
    let copied = text(&mut b, copy);
    assert_eq!(
        copied,
        "function v53(v55) { let v54 = this; let v56 = v6(v54); return v56; } let v52 = v53; l2: for (let v50 = 0, v51 = v6.length; v50 <= v51; ++v50) { break l2; }"
    );
    let original = text(&mut b, unit);
    assert_eq!(
        original,
        "function v9(v2) { let v1 = this; let v7 = v6(v1); return v7; } let v8 = v9; l0: for (let v5 = 0, v90 = v6.length; v5 <= v90; ++v5) { break l0; }"
    );
}

/// What a copy binds and refers to is told in the innermost literal of the copy
/// around it, also behind a literal that is done and in one inside another.
#[test]
fn a_copy_tells_the_literal_of_each_reference() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let value = b.reference(7, 0);
    let returned = b.return_(value);
    let inner = function(&mut b, 3..4, 0, [returned]);
    let value = b.reference(1, 0);
    let first = let_(&mut b, 7, value);
    let second = let_(&mut b, 8, inner);
    let value = b.reference(8, 0);
    let returned = b.return_(value);
    let outer = function(&mut b, 2..3, 0, [first, second, returned]);
    let before = b.reference(5, 0);
    let before = let_(&mut b, 9, before);
    let outer = let_(&mut b, 10, outer);
    let after = b.reference(6, 0);
    let after = let_(&mut b, 11, after);
    let unit = list(&mut b, [before, outer, after]);
    let made = b.literals.len() as u32;
    let mut fresh = Counter { headers: made, ..Default::default() };
    b.copy_list(unit, &mut fresh);
    assert!(fresh.open.is_empty());
    let (outer, inner) = (Some(made), Some(made + 1));
    let bound: Vec<_> = fresh.variables.iter().copied().zip(fresh.bound_in).collect();
    // A parameter is asked for before its literal.
    assert_eq!(bound, [(11, None), (10, None), (2, None), (8, outer), (3, outer), (7, outer), (9, None)]);
    let copy = |source: u32| 50 + bound.iter().position(|bound| bound.0 == source).unwrap() as u32;
    let mut sites: Vec<_> = fresh.sites_in.iter().map(|(named, literal)| (*literal, *named)).collect();
    sites.sort_by_key(|(literal, named)| (*literal, match named { Named::Var(variable) | Named::Import(variable) => *variable }));
    let mut expected = [(None, 5), (None, 6), (outer, 1), (outer, copy(8)), (inner, copy(7))];
    expected.sort_unstable();
    assert_eq!(sites, expected.map(|(literal, variable)| (literal, Named::Var(variable))));
}

/// The span of what an assignment writes, a name or a member, is in the copy.
#[test]
fn a_copy_keeps_the_span_of_an_assigned_target() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let span = oxc_span::Span::new(3, 4);
    let targets: [Value; 3] = [
        |b| b.reference(5, var::ASSIGNED),
        |b| {
            let object = b.reference(5, 0);
            b.dot(object, "field", None, false)
        },
        |b| {
            let (object, index) = (b.reference(5, 0), b.int(1));
            b.index(object, index)
        },
    ];
    for target in targets {
        let (mut target, value) = (target(&mut b), b.int(7));
        *oxc_span::GetSpanMut::span_mut(&mut target.expr) = span;
        let value = b.bin(BinOp::Eq, target, value);
        let copy = b.copy(&value.expr, &mut Counter::default());
        for made in [&value.expr, &copy.expr] {
            let oxc_ast::ast::Expression::AssignmentExpression(node) = made else { unreachable!() };
            assert_eq!(oxc_span::GetSpan::span(&node.left), span);
        }
    }
}

/// What a release gives back, and what is left: no alias, no body, no hole.
#[test]
fn a_release_gives_back_what_the_tree_held() {
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let raw = b.raw("side()", 0, false, 50);
    let (target, name) = (b.reference(5, var::ASSIGNED), b.named("name", true));
    let written = b.bin(BinOp::Eq, target, name);
    let body = [b.exp(raw), b.exp(written)];
    let literal = function(&mut b, 1..2, 0, body);
    let mut given = Vec::new();
    // The literal; two statements, the raw piece, the assignment, its target
    // and its value.
    assert_eq!(b.release(literal, |released| given.push(released)), 7);
    assert_eq!(given.iter().filter(|given| matches!(given, Released::Var { variable: 5, .. })).count(), 1);
    assert_eq!(given.iter().filter(|given| matches!(given, Released::Named { .. })).count(), 1);
    assert_eq!((given.len(), given[0]), (3, Released::Function(0)));

    // A test for `null` and `undefined` is of two references.
    let (left, right, null, undefined) = (b.reference(5, 0), b.reference(5, 0), b.null(), b.undefined(false));
    let (left, right) = (b.bin(BinOp::EqEqEq, left, null), b.bin(BinOp::EqEqEq, right, undefined));
    let test = b.bin(BinOp::Or, left, right);
    given.clear();
    b.release(test, |released| given.push(released));
    assert_eq!(given.iter().filter(|given| matches!(given, Released::Var { variable: 5, .. })).count(), 2);

    // A block, the declaration in it and its value.
    let value = b.reference(6, 0);
    let declared = let_(&mut b, 7, value);
    let inner = list(&mut b, [declared]);
    let block = b.block(inner);
    given.clear();
    assert_eq!(b.release_statement(block, |released| given.push(released)), 3);
    assert!(given.contains(&Released::Binder(7)));

    let last = run(&mut b, 1);
    assert_eq!(seal(&mut b, [last]), "v1();", "the raw piece has no hole");
}

/// One form of `n` parts, sealed; the last two released and copied.
const SHAPES: [&str; 16] = [
    "statements",
    "sequences nested left",
    "sequences nested right",
    "chains nested left",
    "chains nested right",
    "else if",
    "functions nested",
    "functions side by side",
    "no function",
    "elements nested",
    "sequences in elements",
    "directives that are statements",
    "blocks nested",
    "dead declarations",
    "release",
    "copy",
];

fn shape<'a>(b: &mut Builder<'a>, name: &str, n: usize) -> List {
    let mut statements = Vec::new();
    match name {
        "statements" => statements.extend((0..n).map(|_| run(b, 1))),
        "dead declarations" => {
            for _ in 0..n {
                let value = call(b, 1);
                statements.push(b.declare(5, IMPURE_DEAD, Some(value)));
            }
        }
        "sequences in elements" => {
            for _ in 0..n {
                let (first, second) = (call(b, 1), call(b, 2));
                let pair = b.seq(first, second);
                let value = element(b, pair);
                statements.push(b.exp(value));
            }
        }
        "directives that are statements" => {
            for _ in 0..n {
                let literal = bare_directive(b);
                statements.push(let_(b, 9, literal));
            }
        }
        "functions side by side" => {
            for _ in 0..n {
                let body = run(b, 1);
                let literal = function(b, 0..0, 0, [body]);
                statements.push(let_(b, 9, literal));
            }
        }
        // Operands nothing is decided about, n in every statement.
        "no function" => {
            for _ in 0..10 {
                let mut value = call(b, 1);
                for _ in 0..n / 10 {
                    value = b.not(value);
                    value = b.typeof_(value);
                }
                statements.push(b.exp(value));
            }
        }
        "else if" => {
            let mut inner = run(b, 1);
            for _ in 0..n {
                inner = if_else(b, [inner]);
            }
            statements.push(inner);
        }
        "blocks nested" => {
            let mut inner = run(b, 1);
            for _ in 0..n {
                let body = list(b, [inner]);
                inner = b.block(body);
            }
            statements.push(inner);
        }
        "functions nested" | "release" | "copy" => {
            let mut literal = function(b, 0..0, 0, []);
            for level in 1..n {
                let body = [run(b, 1), b.return_(literal)];
                literal = function(b, 1..2, 0, body);
                assert_eq!(level + 1, b.literals.len());
            }
            statements.push(let_(b, 9, literal));
        }
        "elements nested" => {
            let mut inner = b.int(1);
            for _ in 0..n {
                inner = element(b, inner);
            }
            statements.push(b.exp(inner));
        }
        _ => {
            let (left, chain) = (name.ends_with("left"), name.starts_with("chains"));
            let mut value = call(b, 1);
            for _ in 0..n {
                let other = call(b, 2);
                let (first, second) = if left { (value, other) } else { (other, value) };
                value = if chain { b.bin(BinOp::And, first, second) } else { b.seq(first, second) };
            }
            statements.push(b.exp(value));
        }
    }
    list(b, statements)
}

/// Each shape at 1,000 and at 10,000 parts: the steps it is known to cost, a
/// builder that did it once allocates nothing outside the arena, and nothing
/// recurses, on a stack of 256 kB.
#[test]
fn the_seal_costs_its_parts_however_they_nest() {
    let measured = || {
        let names = Names::new();
        SHAPES.map(|name| {
            let cost = [1_000, 10_000].map(|n| {
                let allocator = Allocator::with_capacity(64 << 20);
                let mut b = Builder::new(&allocator);
                let mut cost = 0;
                for warm in [false, true] {
                    b.clear();
                    b.preserve = true;
                    let unit = shape(&mut b, name, n);
                    // The table of bodies grows in the first copy.
                    b.reserve_literals(3 * n);
                    let before = b.steps;
                    let mut fresh = Counter { variables: Vec::with_capacity(2 * n), sites: Vec::with_capacity(8 * n), bound_in: Vec::with_capacity(2 * n), sites_in: Vec::with_capacity(8 * n), open: Vec::with_capacity(n), headers: b.literals.len() as u32, ..Default::default() };
                    let allocations = allocation_counter::measure(|| match name {
                        "release" => {
                            b.release_list(unit, |_| {});
                        }
                        "copy" => {
                            b.copy_list(unit, &mut fresh);
                        }
                        _ => {
                            b.seal(unit, &names).unwrap();
                        }
                    });
                    cost = b.steps - before;
                    if warm {
                        assert_eq!(allocations.count_total, 0, "{name}: {allocations:?}");
                    }
                }
                cost
            });
            (name, cost)
        })
    };
    let costs = std::thread::Builder::new().stack_size(256 << 10).spawn(measured).unwrap().join().unwrap();
    // Both numbers of each, as the document has them: a second visit of a part
    // costs at least one step for each.
    let expected = [
        ("statements", [5_000, 50_000]),
        ("sequences nested left", [3_007, 30_007]),
        ("sequences nested right", [3_007, 30_007]),
        // In print form.
        ("chains nested left", [5, 5]),
        ("chains nested right", [1_006, 10_006]),
        ("else if", [6_007, 60_007]),
        ("functions nested", [8_996, 89_996]),
        ("functions side by side", [9_000, 90_000]),
        // An expression nothing below needs is passed over whole.
        ("no function", [50, 50]),
        ("elements nested", [2_005, 20_005]),
        ("sequences in elements", [7_000, 70_000]),
        ("directives that are statements", [10_000, 100_000]),
        ("blocks nested", [1_005, 10_005]),
        ("dead declarations", [5_000, 50_000]),
        ("release", [5_997, 59_997]),
        ("copy", [6_996, 69_996]),
    ];
    assert_eq!(costs, expected);
}

/// Three texts of OCaml (made with the OCaml compiler, or read in `js_dump.ml`
/// at the line named) that the legacy printer had wrong: both write them.
#[test]
fn a_loop_a_directive_and_a_block_as_both_printers_write_them() {
    fn both(make: impl FnOnce(&mut Random) -> Stmt) -> [String; 2] {
        let resolver = ModulePathResolver::from_compile_options(None, None, Some(ModuleFormat::EsModule), None, None, None, false);
        let mut random = Random::new(1);
        let statement = make(&mut random);
        let program = JsDepsProgram { program: JsProgram::new_in(vec![statement], vec![], random.a), modules: vec![], side_effect: None };
        let options = FileOptions { debug: false, jsx_preserve: false, header: false };
        let text = built(&program, &resolver, options);
        [text, legacy_text(&program, &resolver, &[], options)].map(|text| text.split_whitespace().collect::<Vec<_>>().join(" "))
    }
    fn function(random: &mut Random, body: &[Stmt], directive: Option<&str>) -> Expr {
        let (params, body) = (random.a.ident_list(&[]), random.a.stmt_list(body));
        let directive = directive.map(|directive| random.a.str(directive));
        let info = FunInfo { is_method: false, params, loop_params: None, body, return_unit: false, async_: false, directive };
        let function = random.a.fun_id(info);
        random.a.expr(ExprKind::Fun(function))
    }
    // `js_dump.ml:1299`.
    let [builder, legacy] = both(|random| {
        let (one, body) = (random.number(1), random.a.stmt_list(&[]));
        random.a.stmt(StmtKind::While(None, one, body))
    });
    assert!([&builder, &legacy].iter().all(|text| text.contains("while (true)")), "{builder}\n{legacy}");
    // `js_dump.ml:468`.
    let [builder, legacy] = both(|random| {
        let undefined = random.undefined(false);
        let body = [random.a.stmt(StmtKind::Return(undefined))];
        let literal = function(random, &body, Some("'use x'"));
        let call = random.global("g");
        let call = random.call(call, &[literal], false);
        random.a.stmt(StmtKind::Exp(call))
    });
    assert!([&builder, &legacy].iter().all(|text| text.contains("g(() => {})")), "{builder}\n{legacy}");
    // `js_dump.ml:1262`.
    let [builder, legacy] = both(|random| {
        let body = [random.a.stmt(StmtKind::Debugger), random.a.stmt(StmtKind::Debugger)];
        let literal = function(random, &body, None);
        let ident = random.bind(Bound::Value);
        let decl =
            VarDecl { ident, value: Some(literal), property: LetKind::Strict, ident_info: IdentInfo { used_stats: UsedStats::Used } };
        let decl = random.a.var_id(decl);
        let decl = random.a.stmt(StmtKind::Variable(decl));
        let list = random.a.stmt_list(&[decl]);
        random.a.stmt(StmtKind::Block(list))
    });
    assert!([&builder, &legacy].iter().all(|text| text.contains("function ")), "{builder}\n{legacy}");
}
