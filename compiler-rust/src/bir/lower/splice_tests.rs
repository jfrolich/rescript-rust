//! Random units through both pipelines: the splice against the backend in
//! use's flatten and tail-call passes.
use super::*;
use crate::lambda::{FunctionAttribute, LamLoc};

/// A unit is a function of the seed: xorshift, no other state.
struct Gen<'a> {
    a: &'a mut LamArena,
    seed: u64,
    stamp: i32,
    values: Vec<Ident>,
    mutable: Vec<Ident>,
    /// The parameters of the innermost function that it may assign, as the
    /// loop of a tail-recursive function does: no function assigns the
    /// parameter of another.
    assigned: Vec<Ident>,
    /// Functions in scope with their arity; one is used up to `uses` more
    /// times.
    functions: Vec<(Ident, usize, u32)>,
    fuel: i32,
}

impl Gen<'_> {
    fn next(&mut self, bound: u64) -> u64 {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) % bound
    }
    fn id(&mut self, names: &[&str]) -> Ident {
        self.stamp += 1;
        let name = names[self.next(names.len() as u64) as usize];
        Ident::new(name, self.stamp, IdentFlags::NONE)
    }
    fn constant(&mut self) -> Lam {
        match self.next(5) {
            0 => self.a.true_(),
            1 => self.a.false_(),
            2 => self.a.const_(C::JsNull),
            3 => self.a.unit(),
            _ => {
                let i = self.next(3) as i32;
                self.a.const_(C::Int { i, comment: None })
            }
        }
    }
    fn atom(&mut self) -> Lam {
        match self.next(8) {
            0 | 1 => self.constant(),
            2 if !self.mutable.is_empty() => {
                let at = self.next(self.mutable.len() as u64) as usize;
                self.a.var(self.mutable[at])
            }
            3 => js_global(self.a, "location"),
            _ if !self.values.is_empty() => {
                let at = self.next(self.values.len() as u64) as usize;
                self.a.var(self.values[at])
            }
            _ => self.constant(),
        }
    }
    fn argument(&mut self) -> Lam {
        match self.next(8) {
            0 => ext_call(self.a, &[]),
            1 | 2 if self.fuel > 0 => self.function().0,
            _ => self.atom(),
        }
    }
    fn effect(&mut self) -> Lam {
        let count = self.next(3);
        let args: Vec<_> = (0..count).map(|_| self.argument()).collect();
        ext_call(self.a, &args)
    }
    fn test(&mut self) -> Lam {
        let atom = self.atom();
        if self.next(3) == 0 {
            self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Pnot, &[atom], LamLoc::NONE)
        } else {
            atom
        }
    }
    fn function(&mut self) -> (Lam, usize) {
        let arity = self.next(3) as usize;
        let params: Vec<_> = (0..arity).map(|_| self.id(&["p", "q", "location"])).collect();
        let (values, mutable) = (self.values.len(), self.mutable.len());
        let around = std::mem::take(&mut self.assigned);
        for &param in &params {
            if self.next(8) == 0 { self.assigned.push(param) }
            self.values.push(param);
        }
        let functions = self.functions.len();
        let body = self.body();
        self.assigned = around;
        self.functions.truncate(functions);
        self.values.truncate(values);
        self.mutable.truncate(mutable);
        let mut attr = FunctionAttribute::default();
        match self.next(24) {
            0 => attr.async_ = true,
            1 => attr.directive = Some("use memo".to_string()),
            _ => {}
        }
        let mut function = self.a.function_(arity as i32, &params, body, attr, LamLoc::NONE);
        if arity > 0 && self.next(24) == 0 {
            function = self.a.prim_raw(crate::lambda::lam_primitive::Primitive::PjsFnMethod, &[function], LamLoc::NONE);
        }
        (function, arity)
    }
    fn tail_call(&mut self) -> Lam {
        let live: Vec<_> = (0..self.functions.len()).filter(|&at| self.functions[at].2 > 0).collect();
        let (callee, arity) = if live.is_empty() || self.next(6) == 0 {
            if self.next(2) == 0 { return self.effect() }
            self.function()
        } else {
            let at = live[self.next(live.len() as u64) as usize];
            self.functions[at].2 -= 1;
            let (id, arity, _) = self.functions[at];
            (self.a.var(id), arity)
        };
        let count = if self.next(12) == 0 { self.next(3) as usize } else { arity };
        let args: Vec<_> = (0..count).map(|_| self.argument()).collect();
        call(self.a, callee, &args)
    }
    fn body(&mut self) -> Lam {
        self.fuel -= 1;
        if self.fuel <= 0 {
            return if self.next(2) == 0 { self.tail_call() } else { self.atom() };
        }
        let marks = (self.values.len(), self.mutable.len());
        let body = match self.next(20) {
            0..=6 => {
                let functions = self.functions.len();
                let (value, arity) = self.function();
                let id = self.id(&["f", "g", "location"]);
                let uses = if self.next(5) == 0 { self.next(3) as u32 } else { 1 };
                self.functions.push((id, arity, uses));
                let rest = self.body();
                self.functions.truncate(functions);
                self.a.let_(LetKind::Strict, id, value, rest)
            }
            7 => {
                let functions = self.functions.len();
                let (f, g) = (self.id(&["f", "location"]), self.id(&["g"]));
                let both = self.next(2) == 0;
                self.functions.push((f, 1, 1));
                let (first, _) = self.function();
                let (second, arity) = self.function();
                if both { self.functions.push((g, arity, 1)) }
                let rest = self.body();
                self.functions.truncate(functions);
                if both { self.a.letrec(&[(f, first), (g, second)], rest) } else { self.a.letrec(&[(f, first)], rest) }
            }
            8 | 9 => {
                let value = if self.next(2) == 0 { self.effect() } else { self.atom() };
                let id = self.id(&["x", "y", "location"]);
                self.values.push(id);
                let rest = self.body();
                self.a.let_(LetKind::Strict, id, value, rest)
            }
            10 => {
                let value = self.atom();
                let id = self.id(&["m", "location"]);
                self.mutable.push(id);
                let rest = self.body();
                self.a.let_(LetKind::Variable, id, value, rest)
            }
            11 if !self.mutable.is_empty() || !self.assigned.is_empty() => {
                let at = self.next((self.mutable.len() + self.assigned.len()) as u64) as usize;
                let target = self.mutable.iter().chain(&self.assigned).copied().nth(at).unwrap();
                let value = self.atom();
                let assignment = self.a.assign(target, value);
                let rest = self.body();
                self.a.seq(assignment, rest)
            }
            12 => {
                let effect = self.effect();
                let rest = self.body();
                self.a.seq(effect, rest)
            }
            13..=15 => {
                let test = self.test();
                let (yes, no) = (self.body(), self.body());
                self.a.if_(test, yes, no)
            }
            16 => {
                let body = self.body();
                let exn = self.id(&["e", "location"]);
                self.values.push(exn);
                let handler = self.body();
                self.a.try_(body, exn, handler)
            }
            17 => {
                let test = self.test();
                let id = self.id(&["x", "location"]);
                let value = self.argument();
                self.values.push(id);
                let effect = self.effect();
                self.values.pop();
                let body = self.a.let_(LetKind::Strict, id, value, effect);
                let looped = self.a.while_(test, body);
                let rest = self.body();
                self.a.seq(looped, rest)
            }
            18 => {
                let (test, yes, no) = (self.test(), self.effect(), self.effect());
                let first = self.a.if_(test, yes, no);
                let rest = self.body();
                self.a.seq(first, rest)
            }
            _ => self.tail_call(),
        };
        self.values.truncate(marks.0);
        self.mutable.truncate(marks.1);
        body
    }
}

fn unit_from(a: &mut LamArena, seed: u64, fuel: i32) -> Lam {
    let (p, q) = (Ident::new("a", 20, IdentFlags::NONE), Ident::new("b", 21, IdentFlags::NONE));
    let mut g = Gen { a, seed: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, stamp: 1_000, values: vec![p, q], mutable: vec![], assigned: vec![], functions: vec![], fuel };
    for _ in 0..4 { g.next(2); }
    let body = g.body();
    g.a.function_(2, &[p, q], body, Default::default(), LamLoc::NONE)
}

/// `text` without the numbers of its names: the pass leaves the value of a
/// declaration it marked dead in the tree until the pass that removes it,
/// and the names it reads are reserved until then.
fn unnumbered(text: &str) -> String {
    let mut parts = text.split('$');
    let first = parts.next().unwrap().to_string();
    parts.fold(first, |text, part| text + part.trim_start_matches(|c: char| c.is_ascii_digit()))
}

/// Two thousand random units: functions used once, twice or never, called at
/// a tail with too few, enough or too many arguments, that take functions,
/// constants and variables, in conditionals, loops, handlers and each other.
/// The text is the backend in use's after its flatten and tail-call passes
/// and after all passes, and the splice took a function in most units.
///
/// One form is not made: a function called above its declaration. There the
/// pass maps the function's old statements again after it spliced them and
/// can drop a declaration the live copy still calls
/// (`a_function_called_above_its_declaration_keeps_what_it_calls`).
#[test]
fn random_units_print_as_the_backend_in_use_prints_them() {
    let mut changed = 0;
    for seed in 0..2_000 {
        let build = |a: &mut LamArena| unit_from(a, seed, 2 + (seed % 12) as i32);
        let mut a = LamArena::new();
        let root = build(&mut a);
        let assignable = crate::lambda::lambda_traverse::arena_assigned_variables(&a, root);
        let raw = legacy_text_assigning(build, &[1], &assignable);
        // A value for its effect: no unit has one, and the lowering drops it.
        if raw.lines().any(|line| line.trim().strip_suffix(';').is_some_and(|line| line.chars().all(|c| c.is_alphanumeric() || c == '$'))) {
            continue;
        }
        let before = legacy_text_assigning(build, &[1, 3], &assignable);
        changed += usize::from(before != raw);
        let new = new_text_assigning(build, None, &[], &assignable).0;
        assert_eq!(unnumbered(&new), unnumbered(&before), "seed {seed}");
        let after = legacy_text_assigning(build, &[1, 3, 4, 5, 2, 6], &assignable);
        assert_eq!(new_text_assigning(build, None, &[2, 4, 5, 6], &assignable).0, after, "seed {seed}");
    }
    assert!(changed > 1_000, "{changed}");
}
