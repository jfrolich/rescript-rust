//! Random units through both pipelines: the splice against the backend in
//! use's flatten and tail-call passes.
use super::*;
use crate::lambda::{FunctionAttribute, LamLoc};

/// A unit is a function of the seed: xorshift, no other state.
pub(super) struct Gen<'a> {
    pub(super) a: &'a mut LamArena,
    seed: u64,
    stamp: i32,
    values: Vec<Ident>,
    mutable: Vec<Ident>,
    /// The block literals in scope, with their type; made and read only when
    /// `projections` is set, so the units without it stay what they are for
    /// each seed.
    blocks: Vec<(Ident, Shape)>,
    /// Pairs of a null and an undefined test among the arguments.
    pairs: bool,
    projections: bool,
    /// Functions in scope with their arity; one is used up to `uses` more
    /// times.
    functions: Vec<(Ident, usize, u32)>,
    fuel: i32,
}

/// The type of a block literal: how it is made and how it is read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    Tuple,
    Constructor,
    Record,
    /// Of four fields the first, the third and the fourth, or fewer of them,
    /// are written.
    Sparse,
    Module,
    Inlined,
}
impl Shape {
    pub(super) const ALL: [Shape; 6] = [Shape::Tuple, Shape::Constructor, Shape::Record, Shape::Sparse, Shape::Module, Shape::Inlined];
    const FIELDS: [&'static str; 4] = ["a", "location", "b-c", "d"];
    fn written(self, count: usize) -> &'static [usize] {
        if self == Shape::Sparse { &[0, 2, 3][..count.min(3)] } else { &[0, 1, 2, 3][..count] }
    }
    pub(super) fn tag(self, count: usize) -> crate::lambda::TagInfo {
        use crate::lambda::TagInfo;
        use crate::parser::ast::MutableFlag;
        if self == Shape::Tuple { return TagInfo::Tuple }
        let fields: Vec<_> = self.written(count).iter().map(|&at| (Self::FIELDS[at].to_string(), false)).collect();
        match self {
            Shape::Tuple => unreachable!(),
            Shape::Constructor => TagInfo::constructor("C", 2),
            Shape::Record => TagInfo::record(fields, MutableFlag::Immutable),
            Shape::Sparse => {
                let mut tag = TagInfo::record(fields, MutableFlag::Immutable);
                let TagInfo::Record(record) = &mut tag else { unreachable!() };
                record.sparse = Some(crate::lambda::lam_tag_info::SparseFields::for_test(4, self.written(count).iter().map(|&at| at as u32).collect()));
                tag
            }
            Shape::Module => TagInfo::module(fields.into_iter().map(|(field, _)| field).collect()),
            Shape::Inlined => {
                let TagInfo::Constructor(tag) = TagInfo::constructor("I", 2) else { unreachable!() };
                TagInfo::RecordInlined(Box::new(crate::lambda::lam_tag_info::RecordInlinedTag {
                    name: "I".to_string(),
                    num_nonconst: 2,
                    fields,
                    mutable_flag: MutableFlag::Immutable,
                    runtime: Box::new(crate::types::VariantBlock::Tagged(*tag.runtime)),
                }))
            }
        }
    }
    /// The field at `index` of the type, read from `block`.
    pub(super) fn read(self, a: &mut LamArena, block: Lam, index: usize) -> Lam {
        use crate::lambda::{FieldDbgInfo, lam_primitive::Primitive};
        // A tuple has no names, and can be wider.
        let name = crate::name::Name::new(Self::FIELDS.get(index).unwrap_or(&""));
        let field = match self {
            Shape::Tuple => FieldDbgInfo::Tuple,
            Shape::Constructor => FieldDbgInfo::Variant,
            Shape::Record | Shape::Sparse => FieldDbgInfo::Record { name },
            Shape::Module => FieldDbgInfo::Module { name },
            Shape::Inlined => FieldDbgInfo::RecordInline { name, constructor: crate::lambda::lam_compat::ArmConstructor::UNKNOWN },
        };
        a.prim_raw(Primitive::Pfield(index as i32, field), &[block], LamLoc::NONE)
    }
    pub(super) fn write(self, a: &mut LamArena, block: Lam, index: usize, value: Lam) -> Lam {
        use crate::lambda::{SetFieldDbgInfo, lam_primitive::Primitive};
        let name = crate::name::Name::new(Self::FIELDS[index]);
        a.prim_raw(Primitive::Psetfield(index as i32, SetFieldDbgInfo::RecordSet(name)), &[block, value], LamLoc::NONE)
    }
    pub(super) fn make(self, a: &mut LamArena, elements: &[Lam]) -> Lam {
        use crate::lambda::lam_primitive::{Mutable, Primitive};
        a.prim_raw(Primitive::Pmakeblock(self.tag(elements.len()), Mutable::Immutable), elements, LamLoc::NONE)
    }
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
    /// What a rest or a member read is of: mostly a variable in scope, one
    /// that is assigned too.
    fn record(&mut self) -> Lam {
        if !self.mutable.is_empty() && self.next(3) == 0 {
            let at = self.next(self.mutable.len() as u64) as usize;
            return self.a.var(self.mutable[at]);
        }
        match self.values.len() as u64 {
            count if count != 0 && self.next(8) != 0 => {
                // Two of all, so that a read often meets a rest of its source.
                let at = self.next(count.min(2)) as usize;
                self.a.var(self.values[at])
            }
            _ => js_global(self.a, "location"),
        }
    }
    fn label(&mut self) -> &'static str {
        ["a", "b", "class", "__proto__", "a-b", "location", "TAG"][self.next(7) as usize]
    }
    /// A field, or now and then the tag, which is no field of any label.
    fn member(&mut self) -> Lam {
        if self.next(8) == 0 {
            let record = self.record();
            return self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Pobjtag, &[record], LamLoc::NONE);
        }
        let (record, label) = (self.record(), self.label());
        member(self.a, record, label)
    }
    /// A read of a block in scope, one in five of what a read gives.
    fn projection(&mut self) -> Lam {
        let at = self.next(self.blocks.len() as u64) as usize;
        let (block, shape) = self.blocks[at];
        let (index, block) = (self.next(4) as usize, self.a.var(block));
        let read = shape.read(self.a, block, index);
        if self.next(5) == 0 {
            let (shape, index) = (Shape::ALL[self.next(6) as usize], self.next(4) as usize);
            return shape.read(self.a, read, index);
        }
        read
    }
    /// An element of any class: what a read of it becomes, or what has to be
    /// bound for it.
    fn element(&mut self) -> Lam {
        match self.next(12) {
            0 => self.a.true_(),
            1 => self.a.const_(C::string("text")),
            2 => self.a.unit(),
            3 => {
                let name = ["t_0", "t_a", "t_location", "location"][self.next(4) as usize];
                js_global(self.a, name)
            }
            4 => {
                let module = self.a.global_module(Ident::create_persistent("M"));
                self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Pfield(0, crate::lambda::FieldDbgInfo::Module { name: crate::name::Name::new("m") }), &[module], LamLoc::NONE)
            }
            5 | 6 => {
                let (shape, count) = (Shape::ALL[self.next(6) as usize], 1 + self.next(3) as usize);
                self.fuel -= 1;
                let elements: Vec<_> = (0..count).map(|_| if self.fuel > 0 { self.element() } else { self.constant() }).collect();
                shape.make(self.a, &elements[..count.min(shape.written(count).len())])
            }
            7 => {
                let inner = self.atom();
                self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Psome, &[inner], LamLoc::NONE)
            }
            8 if self.fuel > 0 => self.effect(),
            9 if self.fuel > 0 => self.function().0,
            // A variable an assignment can change before the read.
            10 if !self.mutable.is_empty() => {
                let at = self.next(self.mutable.len() as u64) as usize;
                self.a.var(self.mutable[at])
            }
            _ => self.atom(),
        }
    }
    fn block_of(&mut self, shape: Shape, mut element: impl FnMut(&mut Self) -> Lam) -> Lam {
        let count = shape.written(1 + self.next(4) as usize).len();
        let elements: Vec<_> = (0..count).map(|_| element(self)).collect();
        shape.make(self.a, &elements)
    }
    /// A block declared before the rest of the list, a block of a recursive
    /// group, or a write to an element.
    fn block_body(&mut self) -> Lam {
        let marks = (self.blocks.len(), self.values.len());
        let shape = Shape::ALL[self.next(6) as usize];
        let id = self.id(&["t", "t", "location", "x"]);
        let body = match self.next(8) {
            0 if !self.blocks.is_empty() => {
                let at = self.next(self.blocks.len() as u64) as usize;
                let (block, shape) = self.blocks[at];
                let (index, block, value) = (self.next(4) as usize, self.a.var(block), self.atom());
                let write = shape.write(self.a, block, index, value);
                let rest = self.body();
                self.a.seq(write, rest)
            }
            1 | 2 => {
                // `let rec f = () => .. and t = {..} and g = () => .. and u =
                // {..}`, whose functions read both blocks. A block can be that
                // of a recursive module, `t = (let h = () => ..; {h, ..})`.
                let (f, g, second) = (self.id(&["f"]), self.id(&["g"]), self.id(&["t", "u"]));
                let other = Shape::ALL[self.next(6) as usize];
                self.blocks.extend([(id, shape), (second, other)]);
                let member = |this: &mut Self| {
                    if this.next(3) == 0 { return this.constant() }
                    let (one, two) = (this.projection(), this.effect());
                    let body = ext_call(this.a, &[one]);
                    let body = this.a.seq_raw(two, body);
                    lambda(this.a, &[], body)
                };
                let function = |this: &mut Self| {
                    let read = this.projection();
                    let body = if this.next(2) == 0 { this.body() } else { ext_call(this.a, &[read]) };
                    lambda(this.a, &[], body)
                };
                let (first, last) = (function(self), function(self));
                let block = |this: &mut Self, shape| {
                    if this.next(2) == 0 { return this.block_of(shape, member) }
                    let (h, value) = (this.id(&["h", "t", "location"]), function(this));
                    let block = this.block_of(shape, |this| if this.next(2) == 0 { this.a.var(h) } else { member(this) });
                    this.a.let_(LetKind::Strict, h, value, block)
                };
                let (one, two) = (block(self, shape), block(self, other));
                self.functions.push((f, 0, 1));
                let rest = self.body();
                self.functions.pop();
                self.a.letrec(&[(f, first), (id, one), (g, last), (second, two)], rest)
            }
            _ => {
                let kind = [LetKind::Strict, LetKind::Strict, LetKind::StrictOpt, LetKind::Alias, LetKind::Variable][self.next(5) as usize];
                let block = self.block_of(shape, Self::element);
                self.blocks.push((id, shape));
                if self.next(2) == 0 { self.values.push(id) }
                let rest = self.body();
                self.a.let_(kind, id, block, rest)
            }
        };
        self.blocks.truncate(marks.0);
        self.values.truncate(marks.1);
        body
    }
    fn atom(&mut self) -> Lam {
        if !self.blocks.is_empty() && self.next(2) == 0 {
            return self.projection();
        }
        match self.next(11) {
            8.. => self.member(),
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
        if self.pairs && self.fuel > 0 && self.next(4) == 0 {
            return self.nullish_pair();
        }
        match self.next(8) {
            0 => ext_call(self.a, &[]),
            1 | 2 if self.fuel > 0 => self.function().0,
            _ => self.atom(),
        }
    }
    /// `ext(x) === null || ext(y) === undefined`, `y` mostly made as `x` was: one
    /// tree when it binds nothing, for the printer tests it once then.
    fn nullish_pair(&mut self) -> Lam {
        use crate::lambda::lam_primitive::Primitive;
        // A function called in both is called twice, which no unit says here.
        let functions = std::mem::take(&mut self.functions);
        self.fuel -= 1;
        let (seed, fuel) = (self.seed, self.fuel);
        let first = self.effect();
        let after = self.seed;
        if self.next(4) != 0 {
            (self.seed, self.fuel) = (seed, fuel);
        }
        let second = self.effect();
        self.seed = after;
        self.functions = functions;
        let null = self.a.prim_raw(Primitive::PisNull, &[first], LamLoc::NONE);
        let undefined = self.a.prim_raw(Primitive::PisUndefined, &[second], LamLoc::NONE);
        self.a.prim_raw(Primitive::Psequor, &[null, undefined], LamLoc::NONE)
    }
    /// `{...record} without some labels`.
    fn rest(&mut self) -> Lam {
        let source = self.record();
        let labels: Vec<_> = (0..self.next(4)).map(|_| self.label()).collect();
        rest_of(self.a, source, &labels)
    }
    /// A call, now and then with a rest declared before it or of a record
    /// that is spread: the body of a loop, an operand.
    fn effect(&mut self) -> Lam {
        match self.next(12) {
            0 if self.fuel > 0 => {
                let rest = self.rest();
                let id = self.id(&["rest", "a", "location"]);
                self.values.push(id);
                self.fuel -= 1;
                let effect = self.effect();
                self.values.pop();
                return self.a.let_(LetKind::Strict, id, rest, effect);
            }
            1 => {
                let source = self.record();
                let copy = self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Pduprecord, &[source], LamLoc::NONE);
                return ext_call(self.a, &[copy]);
            }
            _ => {}
        }
        let count = self.next(3);
        let args: Vec<_> = (0..count).map(|_| self.argument()).collect();
        ext_call(self.a, &args)
    }
    fn not(&mut self, value: Lam) -> Lam {
        self.a.prim_raw(crate::lambda::lam_primitive::Primitive::Pnot, &[value], LamLoc::NONE)
    }
    fn test(&mut self) -> Lam {
        let test = if self.next(5) == 0 { self.effect() } else { self.atom() };
        match self.next(6) {
            0 | 1 => self.not(test),
            2 => {
                let once = self.not(test);
                self.not(once)
            }
            _ => test,
        }
    }
    /// What a `switch` reads: no literal, which only the lowering in use
    /// folds (no source gives one, THREE_TREES 11.4, "T4g: the splice").
    fn scrutinee(&mut self) -> Lam {
        if self.next(2) == 0 { return self.effect() }
        match self.values.len() as u64 {
            0 => self.effect(),
            count => {
                let at = self.next(count) as usize;
                self.a.var(self.values[at])
            }
        }
    }
    fn block(&mut self) -> Lam {
        use crate::lambda::lam_primitive::{Mutable, Primitive};
        let count = 1 + self.next(2);
        let items: Vec<_> = (0..count).map(|_| self.argument()).collect();
        self.a.prim_raw(Primitive::Pmakeblock(crate::lambda::TagInfo::Tuple, Mutable::Immutable), &items, LamLoc::NONE)
    }
    fn function(&mut self) -> (Lam, usize) {
        let arity = self.next(3) as usize;
        (self.function_of(arity, None), arity)
    }
    fn call_of(&mut self, callee: Ident, arity: usize) -> Lam {
        let args: Vec<_> = (0..arity).map(|_| self.argument()).collect();
        call_of(self.a, callee, &args)
    }
    /// A function, `itself` the name it can call. It mostly does so in a
    /// branch of its own, which makes it a loop.
    fn function_of(&mut self, arity: usize, itself: Option<Ident>) -> Lam {
        let params: Vec<_> = (0..arity).map(|_| self.id(&["p", "q", "location"])).collect();
        let (values, mutable) = (self.values.len(), self.mutable.len());
        self.values.extend(&params);
        let functions = self.functions.len();
        self.functions.extend(itself.map(|id| (id, arity, 2)));
        let body = match itself {
            Some(id) if self.next(4) > 0 => {
                let (test, again, rest) = (self.test(), self.call_of(id, arity), self.body());
                self.a.if_raw(test, again, rest)
            }
            _ => self.body(),
        };
        self.functions.truncate(functions);
        self.values.truncate(values);
        self.mutable.truncate(mutable);
        let mut attr = FunctionAttribute::default();
        match self.next(24) {
            0 => attr.async_ = true,
            1 => attr.directive = Some("\"use memo\"".to_string()),
            _ => {}
        }
        let mut function = self.a.function_(arity as i32, &params, body, attr, LamLoc::NONE);
        if itself.is_none() && arity > 0 && self.next(24) == 0 {
            function = self.a.prim_raw(crate::lambda::lam_primitive::Primitive::PjsFnMethod, &[function], LamLoc::NONE);
        }
        function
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
    /// `let f = (p, k) => { if (p) { return {...r} without .. } <loop>; let
    /// x = ext(); ext(x, x, r.label) }; f(<constant>, <value>)`: the splice
    /// decides the test, and statements follow the returned rest in its
    /// list.
    fn decided_guard(&mut self) -> Lam {
        let (f, p, k) = (self.id(&["f", "location"]), self.id(&["p"]), self.id(&["k", "location"]));
        self.values.push(k);
        let source = match self.values.first() {
            Some(&first) => first,
            None => k,
        };
        let labels = [self.label(), self.label()];
        let record = self.a.var(source);
        let rest = rest_of(self.a, record, &labels);
        let i = self.id(&["i"]);
        let (from, to, effect) = (self.a.var(k), self.a.var(k), self.effect());
        let looped = self.a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, effect);
        let x = self.id(&["x", "a"]);
        let record = self.a.var(source);
        let read = member(self.a, record, labels[0]);
        let (one, two) = (self.a.var(x), self.a.var(x));
        let used = ext_call(self.a, &[one, two, read]);
        let init = ext_call(self.a, &[]);
        let tail = self.a.let_(LetKind::Strict, x, init, used);
        let tail = self.a.seq_raw(looped, tail);
        self.values.pop();
        let test = self.a.var(p);
        let yes = self.next(3) > 0;
        let body = if yes { self.a.if_raw(test, rest, tail) } else { self.a.if_raw(test, tail, rest) };
        let function = lambda(self.a, &[p, k], body);
        let decided = if self.next(6) == 0 { !yes } else { yes };
        let decided = if decided { self.a.true_() } else { self.a.false_() };
        let argument = self.atom();
        let call = call_of(self.a, f, &[decided, argument]);
        self.a.let_(LetKind::Strict, f, function, call)
    }
    fn body(&mut self) -> Lam {
        self.fuel -= 1;
        if self.fuel <= 0 {
            return if self.next(2) == 0 { self.tail_call() } else { self.atom() };
        }
        if self.projections && self.next(3) == 0 {
            return self.block_body();
        }
        let marks = (self.values.len(), self.mutable.len());
        let body = match self.next(39) {
            0..=6 => {
                let functions = self.functions.len();
                let (value, arity) = self.function();
                let id = self.id(&["f", "g", "location"]);
                let uses = if self.next(5) == 0 { self.next(3) as u32 } else { 1 };
                self.functions.push((id, arity, uses));
                let rest = self.body();
                self.functions.truncate(functions);
                let kind = if self.next(10) == 0 { LetKind::Variable } else { LetKind::Strict };
                self.a.let_(kind, id, value, rest)
            }
            7 | 26 => {
                let functions = self.functions.len();
                let (f, g) = (self.id(&["f", "location"]), self.id(&["g"]));
                let both = self.next(2) == 0;
                let arity = self.next(3) as usize;
                let first = self.function_of(arity, Some(f));
                self.functions.push((f, arity, 1));
                let (second, arity) = self.function();
                if both { self.functions.push((g, arity, 1)) }
                let rest = if self.next(2) == 0 {
                    self.functions[functions].2 = 0;
                    let arity = self.functions[functions].1;
                    self.call_of(f, arity)
                } else {
                    self.body()
                };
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
            11 if !self.mutable.is_empty() => {
                let at = self.next(self.mutable.len() as u64) as usize;
                let target = self.mutable[at];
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
                // Raw: the lowering folds a constant test, and an assignment
                // of a loop can go with the branch.
                self.a.if_raw(test, yes, no)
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
            19 => {
                let (from, to) = (self.scrutinee(), self.scrutinee());
                let i = self.id(&["i", "location"]);
                self.values.push(i);
                let effect = self.effect();
                self.values.pop();
                let looped = self.a.for_(i, from, to, crate::lambda::DirectionFlag::Upto, effect);
                let rest = self.body();
                self.a.seq(looped, rest)
            }
            20 | 21 => {
                use crate::lambda::{SwitchDispatch, SwitchKey};
                let scrutinee = self.scrutinee();
                let actions: Vec<_> = (0..4).map(|_| self.body()).collect();
                let actions = self.a.add_list(&actions);
                let info = self.a.add_switch(false, (0..3).map(SwitchKey::Int), false, std::iter::empty(), true, SwitchDispatch::Direct);
                self.a.switch_raw(scrutinee, actions, info)
            }
            22 => {
                let scrutinee = self.scrutinee();
                let actions: Vec<_> = (0..4).map(|_| self.body()).collect();
                let actions = self.a.add_list(&actions);
                let info = self.a.add_str_switch(["a", "b", "c"], true);
                self.a.string_switch_raw(scrutinee, actions, info)
            }
            23 => {
                let block = self.block();
                let id = self.id(&["t", "location"]);
                let read = self.next(3) > 0;
                if read { self.values.push(id) }
                let rest = self.body();
                self.a.let_(LetKind::Strict, id, block, rest)
            }
            27..=34 => {
                let source = if self.next(8) == 0 { self.argument() } else { self.record() };
                let labels: Vec<_> = (0..self.next(4)).map(|_| self.label()).collect();
                let rest = rest_of(self.a, source, &labels);
                if self.next(6) == 0 {
                    rest
                } else {
                    let id = self.id(&["rest", "a", "location"]);
                    self.values.push(id);
                    let body = self.body();
                    self.a.let_(LetKind::Strict, id, rest, body)
                }
            }
            35 => {
                let (record, label, value) = (self.record(), self.label(), self.atom());
                let write = set_member(self.a, record, label, value);
                let rest = self.body();
                self.a.seq(write, rest)
            }
            36 | 37 => self.decided_guard(),
            _ => self.tail_call(),
        };
        self.values.truncate(marks.0);
        self.mutable.truncate(marks.1);
        body
    }
}

/// The function of the seed: with block literals and reads of them when
/// `projections` is set. Its variables have the stamps from `stamps` on.
pub(super) fn unit_from(a: &mut LamArena, seed: u64, fuel: i32, projections: bool, stamps: i32) -> Lam {
    let (p, q) = (Ident::new("a", stamps + 20, IdentFlags::NONE), Ident::new("b", stamps + 21, IdentFlags::NONE));
    let mut g = Gen { a, seed: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, stamp: stamps + 1_000, values: vec![p, q], mutable: vec![], blocks: vec![], projections, pairs: seed % 4 == 3, functions: vec![], fuel };
    for _ in 0..4 { g.next(2); }
    let body = g.body();
    g.a.function_(2, &[p, q], body, Default::default(), LamLoc::NONE)
}

/// `let run = root`, exported, as a unit.
fn unit_of_function(mut a: LamArena, root: Lam) -> (LamArena, Lam) {
    let run = Ident::new("run", 900, IdentFlags::NONE);
    let end = export_of(&mut a, run);
    let root = a.let_(LetKind::Strict, run, root, end);
    unit_of(a, root)
}

/// Whether the tail-call pass changed a random unit, whether the record-rest
/// pass did, and whether the unit has the form of [`as_in_use`].
pub(super) struct Compared {
    spliced: bool,
    rested: bool,
    left_dead: bool,
    /// What the rule of the block projections did, and whether a declaration
    /// is dead at the end that was not when the lists were closed.
    pub(super) projected: super::super::project::Projected,
}

/// Whether `new` is the text of the backend in use, `legacy(order)`: false
/// where a declaration is dead in an argument of a spliced call. The pass does
/// not map the argument and leaves the declaration, and what it reads counts
/// for the passes that follow (THREE_TREES 11.4, "T4g", what differs). Without
/// such declarations (passes 7 and 8 before pass 4) the text is `new`.
fn as_in_use(what: &str, new: &str, order: &[u8], legacy: impl Fn(&[u8]) -> String) -> bool {
    if new == legacy(order) {
        return true;
    }
    let at = order.iter().position(|&pass| pass == 4).expect("the record-rest pass");
    let without_dead = [&order[..at], &[7, 8], &order[at..]].concat();
    assert_eq!(new, legacy(&without_dead), "{what}");
    false
}

/// What one random unit is compared on: the text of the backend in use
/// after its flatten and tail-call passes, without what the second left dead
/// (`before` in check mode), and after all passes; the names and free lists
/// against the naming pass. With `copied`, the unit is the function twice,
/// the second a copy that prints as the first. `None` for a unit with a
/// value for its effect, which no source gives and the lowering drops; else
/// what the passes did to it.
pub(super) fn random_unit(seed: u64, copied: bool, projections: bool) -> Option<Compared> {
    let build = |a: &mut LamArena| unit_from(a, seed, 2 + (seed % 12) as i32, projections, 0);
    let mut a = LamArena::new();
    let root = build(&mut a);
    let assignable = crate::lambda::lambda_traverse::arena_assigned_variables(&a, root);
    let legacy = |order: &[u8]| if copied { legacy_copied(build, order, &assignable) } else { legacy_text_assigning(build, order, &assignable) };
    let new = |order: &[u8]| if copied { new_copied(build, order) } else { new_text(build, None, order).0 };
    let raw = legacy(&[1]);
    let value = |line: &str| !matches!(line, "continue" | "break") && line.chars().all(|c| c.is_alphanumeric() || c == '$');
    if raw.lines().any(|line| line.trim().strip_suffix(';').is_some_and(value)) {
        return None;
    }
    let what = format!("seed {seed}, copied: {copied}");
    let before = new(&[]);
    let as_before = as_in_use(&what, &before, &[1, 3, 4, 5], legacy);
    let as_after = as_in_use(&what, &new(&[2, 6]), &[1, 3, 4, 5, 2, 6], legacy);
    if !copied {
        let (unit, root) = unit_of_function(a, root);
        names_agree(unit, root, None, false);
    }
    Some(Compared { spliced: legacy(&[1, 3, 8, 7]) != raw, rested: before != legacy(&[1, 3, 8, 7]), left_dead: !(as_before && as_after), projected: lowered_by(build).switch_stats.projected })
}

/// `f; f;` for the function `build` gives, one literal the backend in use
/// shares.
pub(super) fn legacy_copied(build: impl Fn(&mut LamArena) -> Lam, order: &[u8], assignable: &ahash::AHashSet<Ident>) -> String {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let mut compiler = LambdaCompiler::new();
    let compiled = compiler.bir_lower_oracle(&mut a, root, Cont::Value(Tail::No), id("unused", 901));
    let mut block = compiled.prelude;
    for _ in 0..2 {
        block.push(compiler.j.stmt(crate::js_ir::arena::StmtKind::Exp(compiled.expr)));
    }
    legacy_passes(JsDepsProgram { program: JsProgram::new_in(block, vec![], compiler.j), modules: vec![], side_effect: None }, order, assignable)
}

/// `f; f;` with the second literal a copy, as the J normaliser copies a
/// repeated pure function.
pub(super) fn new_copied(build: impl Fn(&mut LamArena) -> Lam, order: &[u8]) -> String {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let input = bridge::import_lambda(&a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    let out = state.realize(Cx::value(), probed);
    let row = crate::bir::lower::out::row_of(&state.arena, out.value.as_ref().unwrap());
    let copy = crate::bir::j::logic::copy_j(&mut state.arena, row);
    let statement = state.arena.new_node(View::SExp { value: copy }, 0);
    state.statements.push(crate::bir::j::rows::Rows::stmt_from_node(statement));
    let out = Probed::Out(out);
    let lowered = if order.contains(&6) { state.complete_shaken(Cx::value(), out) } else { state.complete(Cx::value(), out) };
    lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
    let bridge_j::Exported { mut program, qualified } = bridge_j::export_lowered(&lowered.program).unwrap();
    if order.first() == Some(&2) {
        bridge_j::qualify(&mut program, &qualified);
    }
    printed(&program)
}

#[test]
fn a_target_that_prints_once_names_nothing_more() {
    // `ext(ext(() => ext(a, <global a>)) === null || <the same> === undefined)`:
    // one tree, whose second function is not printed. The replay and the pass
    // read both functions. A function that binds a variable is no function's
    // like in a unit, so both print; for a built tree see `emit/naming.rs`,
    // `a_target_that_binds_and_prints_once_changes_no_name`.
    let v = id("a", 1);
    for binds in [false, true] {
        let build = |a: &mut LamArena| {
            use crate::lambda::lam_primitive::Primitive;
            let mut target = |stamp: i32| {
                let args = [a.var(v), js_global(a, "location")];
                let body = ext_call(a, &args);
                let params = if binds { vec![id("a", stamp)] } else { vec![] };
                let function = lambda(a, &params, body);
                ext_call(a, &[function])
            };
            let (x, y) = (target(20), target(21));
            let null = a.prim_raw(Primitive::PisNull, &[x], LamLoc::NONE);
            let undefined = a.prim_raw(Primitive::PisUndefined, &[y], LamLoc::NONE);
            let pair = a.prim_raw(Primitive::Psequor, &[null, undefined], LamLoc::NONE);
            let body = ext_call(a, &[pair]);
            lambda(a, &[v], body)
        };
        let (text, _) = new_text(build, None, &[2, 6]);
        assert_eq!(text, legacy_text(build, &[1, 3, 4, 5, 2, 6]));
        assert_eq!((text.contains(" == null"), text.matches("=>").count()), (!binds, 1 + usize::from(binds)), "{text}");
        let mut a = LamArena::new();
        let root = build(&mut a);
        let (unit, root) = unit_of_function(a, root);
        names_agree(unit, root, None, false);
    }
}

/// Two thousand random units: functions used once, twice or never, called at
/// a tail with too few, enough or too many arguments, that take functions,
/// constants and variables; in conditionals, loops, handlers, both switches
/// and each other; functions that are loops, and function literals wherever
/// an expression stands. Every eighth is compared once more with its
/// function copied, and every fourth has pairs of a null and an undefined test.
///
/// One form is not made: a function called above its declaration
/// (`a_function_called_above_its_declaration_is_spliced_with_what_it_passes_on`,
/// `a_body_that_is_mapped_three_times_takes_the_functions_as_they_are`).
#[test]
fn random_units_print_as_the_backend_in_use_prints_them() {
    let (mut changed, mut rested, mut dead) = (0, 0, 0);
    let seeds = std::env::var("SPLICE_SEEDS").ok().and_then(|seeds| seeds.parse().ok()).unwrap_or(2_000u64);
    // A second range: `SPLICE_FROM`.
    let from = std::env::var("SPLICE_FROM").ok().and_then(|from| from.parse().ok()).unwrap_or(0u64);
    let mut failures = Failures::default();
    for seed in from..from + seeds {
        if let Some(unit) = failures.of(seed, || random_unit(seed, false, false)) {
            changed += usize::from(unit.spliced);
            rested += usize::from(unit.rested);
            dead += usize::from(unit.left_dead);
        }
        if seed % 8 == 0 {
            failures.of(seed, || random_unit(seed, true, false));
        }
    }
    failures.none();
    println!("{seeds} units: {changed} spliced, {rested} with a rest, {dead} that differ by what is left dead");
    assert!(changed * 2 > seeds as usize && rested * 5 > seeds as usize && dead * 100 <= seeds as usize, "{changed} {rested} {dead}");
}

/// The random units of a test that failed. The test goes on to its last unit, so
/// that a run says how many fail and not only which is the first.
#[derive(Default)]
pub(super) struct Failures(Vec<u64>);
impl Failures {
    /// What `unit` gives for `seed`; nothing when it panics, which is noted.
    pub(super) fn of<T: Default>(&mut self, seed: u64, unit: impl FnOnce() -> T) -> T {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(unit)).unwrap_or_else(|_| {
            self.0.push(seed);
            T::default()
        })
    }
    pub(super) fn none(self) {
        assert!(self.0.is_empty(), "{} units fail, of the seeds {:?}", self.0.len(), self.0);
    }
}

pub(super) fn id(name: &str, stamp: i32) -> Ident {
    Ident::new(name, stamp, IdentFlags::NONE)
}
pub(super) fn int(a: &mut LamArena, i: i32) -> Lam {
    a.const_(C::Int { i, comment: None })
}
/// `record.label`.
pub(super) fn member(a: &mut LamArena, record: Lam, label: &str) -> Lam {
    use crate::lambda::{FieldDbgInfo, lam_primitive::Primitive};
    a.prim_raw(Primitive::Pfield(0, FieldDbgInfo::Record { name: crate::name::Name::new(label) }), &[record], LamLoc::NONE)
}
/// `record.label = value`.
pub(super) fn set_member(a: &mut LamArena, record: Lam, label: &str, value: Lam) -> Lam {
    use crate::lambda::{SetFieldDbgInfo, lam_primitive::Primitive};
    a.prim_raw(Primitive::Psetfield(0, SetFieldDbgInfo::RecordSet(crate::name::Name::new(label))), &[record, value], LamLoc::NONE)
}
/// `{...source}` without `labels`.
pub(super) fn rest_of(a: &mut LamArena, source: Lam, labels: &[&str]) -> Lam {
    let labels = labels.iter().map(|label| label.to_string()).collect();
    a.prim_raw(crate::lambda::lam_primitive::Primitive::PrecordRest(labels), &[source], LamLoc::NONE)
}
/// `(params) => body`.
pub(super) fn lambda(a: &mut LamArena, params: &[Ident], body: Lam) -> Lam {
    a.function_(params.len() as i32, params, body, Default::default(), LamLoc::NONE)
}
/// `ext(args)`, `args` variables.
pub(super) fn ext_of(a: &mut LamArena, args: &[Ident]) -> Lam {
    let args: Vec<_> = args.iter().map(|&arg| a.var(arg)).collect();
    ext_call(a, &args)
}
/// `callee(args)`.
pub(super) fn call_of(a: &mut LamArena, callee: Ident, args: &[Lam]) -> Lam {
    let callee = a.var(callee);
    call(a, callee, args)
}

/// What the splice did in the function `build` gives.
fn spliced_by(build: impl Fn(&mut LamArena) -> Lam) -> super::super::splice::Spliced {
    lowered_by(build).switch_stats.splice
}
/// The function `build` gives, lowered as a unit's value.
pub(super) fn lowered_by(build: impl Fn(&mut LamArena) -> Lam) -> Lowered {
    let mut a = LamArena::new();
    let root = build(&mut a);
    lowered_from(&a, root)
}
pub(super) fn lowered_from(a: &LamArena, root: Lam) -> Lowered {
    let input = bridge::import_lambda(a, root).unwrap();
    let source_root = input.root;
    let mut state = State::new(input);
    let probed = state.probe(Cx::value(), source_root).unwrap();
    state.complete(Cx::value(), probed)
}

/// The unit `let run = <build>`, exported, on both implementations of the
/// interface: equal texts (`shadow_oxc::compare`).
pub(super) fn on_both(build: impl Fn(&mut LamArena) -> Lam) {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let (unit, root) = unit_of_function(a, root);
    if compared_names(unit, root, None, false, false, None).is_none() {
        println!("the naming pass does not support the unit; its texts are compared");
    }
}

/// One rule through both pipelines: equal texts after the tail-call pass and
/// after every pass. Returns the body the first prints for `run`, and how
/// many calls took a function.
pub(super) fn rule(build: impl Fn(&mut LamArena) -> Lam + Copy) -> (String, usize) {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let assignable = crate::lambda::lambda_traverse::arena_assigned_variables(&a, root);
    let text = new_text(build, None, &[]).0;
    assert_eq!(text, legacy_text_assigning(build, &[1, 3, 4, 5], &assignable));
    assert_eq!(new_text(build, None, &[2, 6]).0, legacy_text_assigning(build, &[1, 3, 4, 5, 2, 6], &assignable));
    on_both(build);
    let text = text.trim_start().split("\n\nexport").next().unwrap().to_string();
    (text, spliced_by(build).spliced)
}

/// `(a, b) => { let f = (p, q) => ext(p, q, p); <rest(f)> }`.
fn with_f(a: &mut LamArena, rest: impl Fn(&mut LamArena, Ident) -> Lam) -> Lam {
    with_f_of(a, |a, _, p, q| {
        let body = ext_of(a, &[p, q, p]);
        lambda(a, &[p, q], body)
    }, rest)
}
fn with_f_of(a: &mut LamArena, function: impl Fn(&mut LamArena, Ident, Ident, Ident) -> Lam, rest: impl Fn(&mut LamArena, Ident) -> Lam) -> Lam {
    let (f, p, q) = (id("f", 100), id("p", 101), id("q", 102));
    let function = function(a, f, p, q);
    let rest = rest(a, f);
    let body = a.let_(LetKind::Strict, f, function, rest);
    lambda(a, &[id("a", 1), id("b", 2)], body)
}

/// `f(a, 1)`.
fn f_of_a_and_one(a: &mut LamArena, f: Ident) -> Lam {
    let (first, second) = (a.var(id("a", 1)), int(a, 1));
    call_of(a, f, &[first, second])
}

#[test]
fn a_function_called_once_by_a_tail_call_is_spliced() {
    // A variable and a constant replace their parameters.
    let (text, spliced) = rule(|a| with_f(a, f_of_a_and_one));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  return ext(a, 1, a);\n}", 1));
}

#[test]
fn a_tail_call_in_a_returned_conditional_or_sequence_is_spliced() {
    let (text, spliced) = rule(|a| with_f(a, |a, f| {
        let applied = f_of_a_and_one(a, f);
        let (test, two) = (a.var(id("b", 2)), int(a, 2));
        a.if_raw(test, applied, two)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  if (b) {\n    return ext(a, 1, a);\n  } else {\n    return 2;\n  }\n}", 1));
    let (text, spliced) = rule(|a| with_f(a, |a, f| {
        let applied = f_of_a_and_one(a, f);
        let effect = ext_call(a, &[]);
        a.seq_raw(effect, applied)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  ext();\n  return ext(a, 1, a);\n}", 1));
}

#[test]
fn a_function_with_two_uses_is_not_spliced() {
    let (text, spliced) = rule(|a| with_f(a, |a, f| {
        let first = f_of_a_and_one(a, f);
        let args = [int(a, 2), int(a, 3)];
        let second = call_of(a, f, &args);
        let test = a.var(id("b", 2));
        a.if_raw(test, first, second)
    }));
    assert_eq!(spliced, 0);
    assert!(text.contains("return f(a, 1);\n  } else {\n    return f(2, 3);"), "{text}");
}

#[test]
fn a_use_a_splice_takes_away_does_not_make_the_other_use_the_only_one() {
    // `let g = z => ext(); let f = ...; if (b) { return g(f) } else { return
    // f(a, 1) }`: the splice of `g` drops the use of `f` that was its
    // argument. The statuses are read once, before any splice: `f` was used
    // twice and stays.
    let (text, spliced) = rule(|a| with_f(a, |a, f| {
        let (g, z) = (id("g", 110), id("z", 111));
        let body = ext_call(a, &[]);
        let function = lambda(a, &[z], body);
        let argument = a.var(f);
        let first = call_of(a, g, &[argument]);
        let second = f_of_a_and_one(a, f);
        let test = a.var(id("b", 2));
        let branches = a.if_raw(test, first, second);
        a.let_(LetKind::Strict, g, function, branches)
    }));
    assert_eq!(spliced, 1);
    assert!(text.contains("let f = (p, q) => ext(p, q, p);\n"), "{text}");
    assert!(text.contains("return ext();\n  } else {\n    return f(a, 1);"), "{text}");
}

#[test]
fn only_a_call_with_as_many_arguments_as_parameters_is_spliced() {
    for (count, expected) in [(1, 0), (2, 1), (3, 0)] {
        let (text, spliced) = rule(|a| with_f(a, |a, f| {
            let args: Vec<_> = (0..count).map(|i| int(a, i)).collect();
            call_of(a, f, &args)
        }));
        assert_eq!(spliced, expected, "{count}: {text}");
        assert_eq!(text.contains("let f = "), expected == 0, "{count}: {text}");
    }
}

#[test]
fn an_argument_that_is_no_variable_or_constant_is_declared() {
    // `p` is declared; `q` is never read and its argument is declared too,
    // for its effect: dead, it prints as that.
    let (text, spliced) = rule(|a| with_f_of(a, |a, _, p, q| {
        let body = ext_of(a, &[p, p]);
        lambda(a, &[p, q], body)
    }, |a, f| {
        let (first, second) = (ext_call(a, &[]), ext_of(a, &[id("a", 1)]));
        call_of(a, f, &[first, second])
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  let p = ext();\n  ext(a);\n  return ext(p, p);\n}", 1));
}

#[test]
fn a_parameter_that_is_never_read_takes_the_use_of_its_argument() {
    // `let y = ext(); let f = (p, q) => ext(p); return f(1, y)`: `y` loses
    // its last use after the seal read its status. Its declaration stays, and
    // is dead with an effect at the end: the statement `ext()`.
    let y = id("y", 120);
    let build = |a: &mut LamArena| with_f_of(a, |a, _, p, q| {
        let body = ext_of(a, &[p]);
        lambda(a, &[p, q], body)
    }, |a, f| {
        let (one, read) = (int(a, 1), a.var(y));
        let applied = call_of(a, f, &[one, read]);
        let value = ext_call(a, &[]);
        a.let_(LetKind::Strict, y, value, applied)
    });
    let (text, spliced) = rule(build);
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  ext();\n  return ext(1);\n}", 1));
}

/// `(a, b) => { let rec f = p => <body(f, p)>; return f(a) }`.
fn with_loop(a: &mut LamArena, body: impl Fn(&mut LamArena, Ident, Ident) -> Lam) -> Lam {
    let (f, p) = (id("f", 100), id("p", 101));
    let body = body(a, f, p);
    let function = lambda(a, &[p], body);
    let read = a.var(id("a", 1));
    let applied = call_of(a, f, &[read]);
    let body = a.letrec(&[(f, function)], applied);
    lambda(a, &[id("a", 1), id("b", 2)], body)
}

#[test]
fn a_parameter_a_self_tail_call_assigns_is_declared() {
    // `let rec f = p => ext(p) ? f(ext()) : ext(p)`.
    let (text, spliced) = rule(|a| with_loop(a, |a, f, p| {
        let (test, next, last) = (ext_of(a, &[p]), ext_call(a, &[]), ext_of(a, &[p]));
        let again = call_of(a, f, &[next]);
        a.if_raw(test, again, last)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  let _p = a;\n  while (true) {\n    let p = _p;\n    if (!ext(p)) {\n      return ext(p);\n    }\n    _p = ext();\n    continue;\n  };\n}", 1));
}

#[test]
fn a_loop_whose_self_call_is_folded_away_keeps_its_parameter() {
    // `let rec f = p => { ext(p); if ("a" === "b") { f(ext()) } else { ext(p)
    // } }`: the lowering folds the test, and the assignment goes with the
    // branch. The parameter is still one the loop assigns
    // (`Js_fun_env.no_tailcall`).
    let (text, spliced) = rule(|a| with_loop(a, |a, f, p| {
        let [left, right] = ["a", "b"].map(|text| a.const_(C::string(text)));
        let test = a.prim_raw(crate::lambda::lam_primitive::Primitive::Pstringcomp(crate::lambda::Comparison::Eq), &[left, right], LamLoc::NONE);
        let (next, last) = (ext_call(a, &[]), ext_of(a, &[p]));
        let again = call_of(a, f, &[next]);
        let rest = a.if_raw(test, again, last);
        let first = ext_of(a, &[p]);
        a.seq_raw(first, rest)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  let _p = a;\n  while (true) {\n    let p = _p;\n    ext(p);\n    return ext(p);\n  };\n}", 1));
}

#[test]
fn an_argument_that_is_assigned_or_global_is_declared() {
    // `let m = 0; m = 1; return f(m, <global location>)`.
    let m = id("m", 130);
    let (text, spliced) = rule(|a| with_f(a, |a, f| {
        let (first, second) = (a.var(m), js_global(a, "location"));
        let applied = call_of(a, f, &[first, second]);
        let one = int(a, 1);
        let assignment = a.assign(m, one);
        let rest = a.seq_raw(assignment, applied);
        let zero = int(a, 0);
        a.let_(LetKind::Variable, m, zero, rest)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  let m = 0;\n  m = 1;\n  let p = m;\n  let q = location;\n  return ext(p, q, p);\n}", 1));
}

#[test]
fn a_function_declared_as_a_variable_is_not_spliced() {
    // `let f = p => ext(p, p); return f(1)`, `f` declared with the kind of a
    // variable the source assigns (`property = Alias | StrictOpt | Strict`,
    // js_pass_tailcall_inline.ml:253).
    for (kind, expected) in [(LetKind::Strict, 1), (LetKind::Variable, 0)] {
        let (text, spliced) = rule(|a| {
            let (f, p) = (id("f", 100), id("p", 101));
            let body = ext_of(a, &[p, p]);
            let function = lambda(a, &[p], body);
            let one = int(a, 1);
            let applied = call_of(a, f, &[one]);
            let body = a.let_(kind, f, function, applied);
            lambda(a, &[], body)
        });
        assert_eq!((spliced, text.contains("return f(1);")), (expected, expected == 0), "{text}");
    }
}

#[test]
fn the_names_in_a_dead_function_do_not_number_those_that_stay() {
    // `f = (flag, y) => { if (flag) { ext(<global location>); ext(<global
    // location>) }; ext(y); ext(y) }; let location = ext(a); ext(location);
    // return f(false, location)`. The pass keeps the old value of `f` until
    // the next one, and the global it reads would make the local
    // `location$1` in the comparison between the two: check mode empties the
    // dead declaration first.
    let (text, spliced) = rule(|a| with_f_of(a, |a, _, p, q| {
        let read = |a: &mut LamArena| {
            let global = js_global(a, "location");
            ext_call(a, &[global])
        };
        let (first, second) = (read(a), read(a));
        let (test, both, unit) = (a.var(p), a.seq_raw(first, second), a.unit());
        let guarded = a.if_raw(test, both, unit);
        let (once, again) = (ext_of(a, &[q]), ext_of(a, &[q]));
        let rest = a.seq_raw(once, again);
        let body = a.seq_raw(guarded, rest);
        lambda(a, &[p, q], body)
    }, |a, f| {
        let location = id("location", 150);
        let (no, read) = (a.false_(), a.var(location));
        let applied = call_of(a, f, &[no, read]);
        let used = ext_of(a, &[location]);
        let rest = a.seq_raw(used, applied);
        let value = ext_of(a, &[id("a", 1)]);
        a.let_(LetKind::Strict, location, value, rest)
    }));
    assert_eq!(spliced, 1);
    assert!(text.contains("let location = ext(a);") && !text.contains('$'), "{text}");
}

#[test]
fn a_branch_a_constant_keeps_is_spliced_into_before_it_is_placed() {
    // `let g = q => ext(q, q); let f = (p, q) => p ? g(1) : 2; return f(true,
    // 1)`: the branch that stays is the one statement `return g(1)`, which
    // takes the place of the `if` without a list of its own.
    let (g, r) = (id("g", 160), id("r", 161));
    let (text, spliced) = rule(|a| with_f_of(a, |a, _, p, q| {
        let one = int(a, 1);
        let (test, applied, two) = (a.var(p), call_of(a, g, &[one]), int(a, 2));
        let body = a.if_raw(test, applied, two);
        lambda(a, &[p, q], body)
    }, |a, f| {
        let args = [a.true_(), int(a, 1)];
        let applied = call_of(a, f, &args);
        let body = ext_of(a, &[r, r]);
        let function = lambda(a, &[r], body);
        a.let_(LetKind::Strict, g, function, applied)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  return ext(1, 1);\n}", 2));
}

#[test]
fn a_test_on_a_parameter_replaced_by_a_constant_keeps_one_branch() {
    // `f = (p, q) => { if (p) { ext(1) }; if (!q) { ext(2) }; ext(p ? 3 : 4) }`
    // with a boolean and an integer.
    let body = |a: &mut LamArena, _: Ident, p: Ident, q: Ident| {
        let guarded = |a: &mut LamArena, test: Lam, i: i32| {
            let i = int(a, i);
            let (effect, unit) = (ext_call(a, &[i]), a.unit());
            a.if_raw(test, effect, unit)
        };
        let test = a.var(p);
        let first = guarded(a, test, 1);
        let read = a.var(q);
        let test = a.prim_raw(crate::lambda::lam_primitive::Primitive::Pnot, &[read], LamLoc::NONE);
        let second = guarded(a, test, 2);
        let (test, three, four) = (a.var(p), int(a, 3), int(a, 4));
        let chosen = a.if_raw(test, three, four);
        let last = ext_call(a, &[chosen]);
        let rest = a.seq_raw(second, last);
        let body = a.seq_raw(first, rest);
        lambda(a, &[p, q], body)
    };
    for (truth, number, expected) in [
        (true, 0, "  ext(1);\n  ext(2);\n  return ext(3);\n"),
        (false, 5, "return ext(4);\n"),
    ] {
        let (text, spliced) = rule(|a| with_f_of(a, body, |a, f| {
            let (first, second) = (if truth { a.true_() } else { a.false_() }, int(a, number));
            call_of(a, f, &[first, second])
        }));
        assert_eq!(spliced, 1);
        assert!(text.contains(expected) && !text.contains("if ("), "{text}");
    }
    // `null` and `undefined` replace the parameter and decide nothing.
    let (text, spliced) = rule(|a| with_f_of(a, body, |a, f| {
        let (first, second) = (a.const_(C::JsNull), a.unit());
        call_of(a, f, &[first, second])
    }));
    assert_eq!(spliced, 1);
    assert!(text.contains("if (null)") && text.contains("if (!undefined)"), "{text}");
}

#[test]
fn a_binding_of_the_name_of_a_parameter_ends_its_replacement() {
    // `f = (p, q) => { ext(p); <form binding another p>; ext(p, q) }` for a
    // declaration, a parameter, a loop variable and a catch variable: the
    // inner `p` is a variable of its own.
    let forms: [fn(&mut LamArena, Ident) -> Lam; 4] = [
        |a, inner| {
            let (value, effect) = (ext_call(a, &[]), ext_of(a, &[inner, inner]));
            a.let_(LetKind::Strict, inner, value, effect)
        },
        |a, inner| {
            let read = ext_of(a, &[inner, inner]);
            let function = lambda(a, &[inner], read);
            ext_call(a, &[function])
        },
        |a, inner| {
            let (from, to, read) = (int(a, 0), int(a, 3), ext_of(a, &[inner]));
            a.for_(inner, from, to, crate::lambda::DirectionFlag::Upto, read)
        },
        |a, inner| {
            let (body, read) = (ext_call(a, &[]), ext_of(a, &[inner]));
            a.try_(body, inner, read)
        },
    ];
    for (at, form) in forms.into_iter().enumerate() {
        let (text, spliced) = rule(|a| with_f_of(a, |a, _, p, q| {
            let last = ext_of(a, &[p, q]);
            let form = form(a, id("p", 140));
            let rest = a.seq_raw(form, last);
            let first = ext_of(a, &[p]);
            let body = a.seq_raw(first, rest);
            lambda(a, &[p, q], body)
        }, f_of_a_and_one));
        assert_eq!(spliced, 1);
        assert!(text.contains("ext(a);\n") && text.contains("return ext(a, 1);\n") && text.contains("ext(p"), "{at}: {text}");
    }
}

#[test]
fn a_method_an_async_function_and_one_with_a_directive_are_never_spliced() {
    type Form = fn(&mut LamArena, Ident, Ident, Lam) -> Lam;
    let forms: [(Form, bool); 4] = [
        (|a, p, q, body| lambda(a, &[p, q], body), true),
        (|a, p, q, body| {
            let function = lambda(a, &[p, q], body);
            a.prim_raw(crate::lambda::lam_primitive::Primitive::PjsFnMethod, &[function], LamLoc::NONE)
        }, false),
        (|a, p, q, body| a.function_(2, &[p, q], body, FunctionAttribute { async_: true, ..Default::default() }, LamLoc::NONE), false),
        (|a, p, q, body| a.function_(2, &[p, q], body, FunctionAttribute { directive: Some("use memo".into()), ..Default::default() }, LamLoc::NONE), false),
    ];
    for (at, (form, spliced)) in forms.into_iter().enumerate() {
        // Declared, and called in place.
        let (text, count) = rule(|a| with_f_of(a, |a, _, p, q| {
            let body = ext_of(a, &[p, q]);
            form(a, p, q, body)
        }, f_of_a_and_one));
        assert_eq!(count, usize::from(spliced), "{at}: {text}");
        let (text, count) = rule(|a| {
            let (p, q) = (id("p", 101), id("q", 102));
            let body = ext_of(a, &[p, q]);
            let function = form(a, p, q, body);
            let args = [int(a, 1), int(a, 2)];
            let applied = call(a, function, &args);
            lambda(a, &[id("a", 1), id("b", 2)], applied)
        });
        assert_eq!(count, usize::from(spliced), "in place, {at}: {text}");
    }
}

#[test]
fn an_exported_function_is_not_spliced() {
    // `let f = p => ext(p, p); let run = () => f(1); export {f, run}`: `f`
    // has one use, a tail call, and stays.
    use crate::bir::shadow::LowerCheck;
    use crate::lambda::lam_primitive::{Mutable, Primitive};
    let mut a = LamArena::new();
    let (f, p, run) = (id("f", 10), id("p", 11), id("run", 12));
    let read = [a.var(f), a.var(run)];
    let exports = a.prim_raw(Primitive::Pmakeblock(crate::lambda::TagInfo::ModuleExport(vec![f, run]), Mutable::Immutable), &read, LamLoc::NONE);
    let one = int(&mut a, 1);
    let applied = call_of(&mut a, f, &[one]);
    let caller = lambda(&mut a, &[], applied);
    let rest = a.let_(LetKind::Strict, run, caller, exports);
    let (global, first, second) = (js_global(&mut a, "ext"), a.var(p), a.var(p));
    let body = call(&mut a, global, &[first, second]);
    let callee = lambda(&mut a, &[p], body);
    let root = a.let_(LetKind::Strict, f, callee, rest);
    let mut compiler = LambdaCompiler::new();
    let (_, check) = compiler.compile_deps_program_with_lower_check::<true>(a, root, Default::default());
    let Some(LowerCheck::Supported(pair)) = check else { panic!("supported unit") };
    let print = |p: &JsDepsProgram| crate::js_ir::print_deps_program_with_directives_and_options(p, None, &[], false, false, false);
    let text = print(&pair.programs[1]);
    assert_eq!(text, print(&pair.programs[0]));
    assert!(text.contains("return f(1);"), "{text}");
    assert_eq!(pair.stats.splice.spliced, 0);
}

#[test]
fn a_function_that_calls_itself_is_not_spliced_into_itself() {
    // `let rec f = p => ext(() => f(p))`, read once more outside: two uses.
    // And read nowhere else: its one use is a tail call in its own body, so it
    // is dead, and OCaml drops it (`own` in `unused_recursive_functions.res`).
    for outside in [true, false] {
        let (text, spliced) = rule(|a| {
            let (f, p) = (id("f", 100), id("p", 101));
            let read = a.var(p);
            let again = call_of(a, f, &[read]);
            let closure = lambda(a, &[], again);
            let body = ext_call(a, &[closure]);
            let function = lambda(a, &[p], body);
            let rest = if outside { ext_of(a, &[f]) } else { ext_call(a, &[]) };
            let body = a.letrec(&[(f, function)], rest);
            lambda(a, &[], body)
        });
        assert_eq!(spliced, 0, "{text}");
        assert_eq!(text.contains("f(p)"), outside, "{text}");
    }
}

#[test]
fn a_function_called_above_its_declaration_is_spliced_with_what_it_passes_on() {
    // `let m = y => ext(y); let h = k => ext(k, k); let rec f = x => g(x) and
    // g = y => h(() => m(y)); ext(f, f)`. `h` is spliced into `g`, and `g` at
    // the call above it, where its statements are mapped again: `m` is
    // spliced into the closure then. The old `g` is dead and is not mapped, so
    // it takes nothing the live copy calls. OCaml loses the closure there
    // (THREE_TREES 11.4, "forms where OCaml's program does not run", 1).
    let build = |a: &mut LamArena| {
        let (m, h, f, g, k, x, y, z) = (id("m", 50), id("h", 51), id("f", 52), id("g", 53), id("k", 54), id("x", 55), id("y", 56), id("z", 57));
        let read = a.var(x);
        let body = call_of(a, g, &[read]);
        let first = lambda(a, &[x], body);
        let read = a.var(y);
        let body = call_of(a, m, &[read]);
        let closure = lambda(a, &[], body);
        let body = call_of(a, h, &[closure]);
        let second = lambda(a, &[y], body);
        let rest = ext_of(a, &[f, f]);
        let rest = a.letrec(&[(f, first), (g, second)], rest);
        let body = ext_of(a, &[k, k]);
        let function = lambda(a, &[k], body);
        let rest = a.let_(LetKind::Strict, h, function, rest);
        let body = ext_of(a, &[z]);
        let function = lambda(a, &[z], body);
        let rest = a.let_(LetKind::Strict, m, function, rest);
        lambda(a, &[], rest)
    };
    let (text, spliced) = rule(build);
    assert_eq!((text.as_str(), spliced), ("function run() {\n  let f = x => {\n    let k = () => ext(x);\n    return ext(k, k);\n  };\n  return ext(f, f);\n}", 3));
}

#[test]
fn a_group_that_only_calls_itself_goes() {
    // `let rec f_0 = x => { ext(x, x); f_1(x) } and .. f_n = x => ..f_0(x)`,
    // `n` functions in a ring that nothing else calls, then `ext(a, b)`; with
    // `closure` each call stands in a function of its own, an argument. With
    // `outside`, `ext(f_0, f_0)`: they stay. A ring of one without a closure
    // is a loop, and calls nothing.
    let (x, a_, b_) = (id("x", 60), id("a", 1), id("b", 2));
    for (count, closure, outside) in [(1, false, false), (1, true, false), (2, true, false), (2, false, false), (3, false, false), (2, false, true)] {
        let ring: Vec<_> = (0..count).map(|at| id("f", 50 + at as i32)).collect();
        let build = |a: &mut LamArena| {
            let functions: Vec<_> = (0..count).map(|at| {
                let read = a.var(x);
                let mut call = call_of(a, ring[(at + 1) % count], &[read]);
                if closure {
                    let inner = lambda(a, &[], call);
                    call = ext_call(a, &[inner]);
                }
                let effect = ext_of(a, &[x, x]);
                let body = a.seq_raw(effect, call);
                (ring[at], lambda(a, &[x], body))
            }).collect();
            let rest = if outside { ext_of(a, &[ring[0], ring[0]]) } else { ext_of(a, &[a_, b_]) };
            let rest = a.letrec(&functions, rest);
            lambda(a, &[a_, b_], rest)
        };
        let (text, _) = rule(build);
        if outside {
            assert!(text.contains("let f = "), "{text}");
        } else {
            assert_eq!(text, "function run(a, b) {\n  return ext(a, b);\n}", "{count} {closure}");
        }
    }
}

#[test]
fn a_body_that_is_mapped_three_times_takes_the_functions_as_they_are() {
    // `let h = q => ext(q, q); let i = r => ext(r, r); let rec c = x => d(x)
    // and d = y => e(y) and e = p => { let f = k => ext(k, p); return h(() =>
    // i(() => f(1))) }; ext(c, c)`. The body of `e` is mapped where it stands,
    // in `d` and in `c`, and each time one closure deeper. `f` is spliced the
    // third time, when its `p` is `y`, and then `x`.
    let (c, d, e, f, h, i) = (id("c", 50), id("d", 51), id("e", 52), id("f", 53), id("h", 54), id("i", 55));
    let (k, p, q, r, x, y) = (id("k", 60), id("p", 61), id("q", 62), id("r", 63), id("x", 64), id("y", 65));
    let (text, spliced) = rule(|a| {
        let one = int(a, 1);
        let applied = call_of(a, f, &[one]);
        let inner = lambda(a, &[], applied);
        let applied = call_of(a, i, &[inner]);
        let outer = lambda(a, &[], applied);
        let applied = call_of(a, h, &[outer]);
        let result = ext_of(a, &[k, p]);
        let function = lambda(a, &[k], result);
        let body = a.let_(LetKind::Strict, f, function, applied);
        let third = lambda(a, &[p], body);
        let [first, second] = [(d, x), (e, y)].map(|(callee, parameter)| {
            let read = a.var(parameter);
            let applied = call_of(a, callee, &[read]);
            lambda(a, &[parameter], applied)
        });
        let rest = ext_of(a, &[c, c]);
        let mut body = a.letrec(&[(c, first), (d, second), (e, third)], rest);
        for (callee, parameter) in [(i, r), (h, q)] {
            let result = ext_of(a, &[parameter, parameter]);
            let function = lambda(a, &[parameter], result);
            body = a.let_(LetKind::Strict, callee, function, body);
        }
        lambda(a, &[], body)
    });
    assert_eq!((text.as_str(), spliced), ("function run() {\n  let c = x => {\n    let q = () => {\n      let r = () => ext(1, x);\n      return ext(r, r);\n    };\n    return ext(q, q);\n  };\n  return ext(c, c);\n}", 5));
}

#[test]
fn functions_that_splice_into_each_other_print_as_one() {
    // `let h = (r, s) => ext(r, s, <fn reading r>); let g = (p, q) => h(q, p);
    // let f = (m, n) => g(n, 1); return f(ext(), a)`, declared in that order
    // and each inside the next. The parameter of one is the argument of the
    // next, so `s` is `p` is `n` is `a`.
    let (f, g, h) = (id("f", 10), id("g", 11), id("h", 12));
    let (m, n, p, q, r, s) = (id("m", 20), id("n", 21), id("p", 22), id("q", 23), id("r", 24), id("s", 25));
    for nested in [false, true] {
        let build = |a: &mut LamArena| {
            let read = ext_of(a, &[r]);
            let closure = lambda(a, &[], read);
            let args = [a.var(r), a.var(s), closure];
            let body = ext_call(a, &args);
            let innermost = lambda(a, &[r, s], body);
            let args = [a.var(q), a.var(p)];
            let mut middle = call_of(a, h, &args);
            if nested { middle = a.let_(LetKind::Strict, h, innermost, middle) }
            let middle = lambda(a, &[p, q], middle);
            let args = [a.var(n), int(a, 1)];
            let mut outer = call_of(a, g, &args);
            if nested { outer = a.let_(LetKind::Strict, g, middle, outer) }
            let outer = lambda(a, &[m, n], outer);
            let args = [ext_call(a, &[]), a.var(id("a", 1))];
            let mut body = call_of(a, f, &args);
            body = a.let_(LetKind::Strict, f, outer, body);
            if !nested {
                body = a.let_(LetKind::Strict, g, middle, body);
                body = a.let_(LetKind::Strict, h, innermost, body);
            }
            lambda(a, &[id("a", 1), id("b", 2)], body)
        };
        let (text, spliced) = rule(build);
        assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  ext();\n  return ext(1, a, () => ext(1));\n}", 3), "{nested}");
    }
}

#[test]
fn a_function_that_declares_names_of_the_list_it_is_spliced_into_is_renumbered() {
    // `let x = ext(); let f = (p, q) => { let x = ext(p); ext(x, x, q) };
    // return f(x, 1)`: the two `x` end up in one list.
    let (outer, inner) = (id("x", 30), id("x", 31));
    let (text, spliced) = rule(|a| with_f_of(a, |a, _, p, q| {
        let result = ext_of(a, &[inner, inner, q]);
        let value = ext_of(a, &[p]);
        let body = a.let_(LetKind::Strict, inner, value, result);
        lambda(a, &[p, q], body)
    }, |a, f| {
        let (read, one) = (a.var(outer), int(a, 1));
        let applied = call_of(a, f, &[read, one]);
        let value = ext_call(a, &[]);
        a.let_(LetKind::Strict, outer, value, applied)
    }));
    assert_eq!((text.as_str(), spliced), ("function run(a, b) {\n  let x = ext();\n  let x$1 = ext(x);\n  return ext(x$1, x$1, 1);\n}", 1));
}

#[test]
fn a_tail_call_in_an_argument_is_spliced_only_when_the_list_is_visited_again() {
    // `let m = z => ext(z); return f(a, () => m(b))`: the pass binds the
    // arguments of a call it inlines without visiting them, so `m` stays.
    // Below `let g = () => { ...; return f(a, () => m(b)) }; return g()` too:
    // a list is mapped from its end, so the call takes `g` before the pass
    // came to its declaration. In `let rec h = () => g() and g = ..` the
    // declaration comes first. The body is mapped again at the call, and `m`
    // is spliced.
    let (g, h, m, z) = (id("g", 41), id("h", 44), id("m", 42), id("z", 43));
    for (form, count) in [1, 2, 3].into_iter().enumerate() {
        let (text, spliced) = rule(|a| {
            let read = a.var(id("b", 2));
            let body = call_of(a, m, &[read]);
            let closure = lambda(a, &[], body);
            let (f, p, q) = (id("f", 100), id("p", 101), id("q", 102));
            let first = a.var(id("a", 1));
            let mut body = call_of(a, f, &[first, closure]);
            if form != 0 {
                let function = lambda(a, &[], body);
                let applied = call_of(a, g, &[]);
                body = if form == 1 {
                    a.let_(LetKind::Strict, g, function, applied)
                } else {
                    let caller = lambda(a, &[], applied);
                    let rest = ext_of(a, &[h, h]);
                    a.letrec(&[(h, caller), (g, function)], rest)
                };
            }
            let result = ext_of(a, &[p, q, q]);
            let function = lambda(a, &[p, q], result);
            let body = a.let_(LetKind::Strict, f, function, body);
            let result = ext_of(a, &[z]);
            let function = lambda(a, &[z], result);
            let body = a.let_(LetKind::Strict, m, function, body);
            lambda(a, &[id("a", 1), id("b", 2)], body)
        });
        assert_eq!(spliced, count, "{text}");
        assert_eq!(text.contains("let m = "), form != 2, "{text}");
    }
}

#[test]
fn the_references_that_go_with_a_spliced_call_are_free_in_no_function() {
    // `y => { let f = (p, q) => ext(p); return () => f(1, y) }`: the closure
    // reads neither `f` nor `y` after the splice, so it reserves neither
    // name.
    let mut a = LamArena::new();
    let (y, f, p, q) = (id("y", 40), id("f", 41), id("p", 42), id("q", 43));
    let args = [int(&mut a, 1), a.var(y)];
    let applied = call_of(&mut a, f, &args);
    let closure = lambda(&mut a, &[], applied);
    let body = ext_of(&mut a, &[p]);
    let function = lambda(&mut a, &[p, q], body);
    let body = a.let_(LetKind::Strict, f, function, closure);
    let root = lambda(&mut a, &[y], body);
    let (unit, root) = unit_of_function(a, root);
    names_agree(unit, root, None, false);
}

/// `lowered_from` at 1,000 and at 10,000.
pub(super) fn at_two_sizes(build: impl Fn(&mut LamArena, usize) -> Lam) -> [Lowered; 2] {
    [1_000, 10_000].map(|count| {
        let mut a = LamArena::new();
        let root = build(&mut a, count);
        let lowered = lowered_from(&a, root);
        lowered.program.arena.validate(Some(lowered.program.root)).unwrap();
        lowered
    })
}

#[test]
fn ten_thousand_declarations_half_of_them_spliced_cost_linear_steps() {
    // `let f_i = p => ext(p, p); let g_i = () => f_i(1); ext(g_i, g_i)`: each
    // `f_i` is spliced into its `g_i`.
    let [small, large] = at_two_sizes(|a, count| {
        let mut body = a.const_(C::JsNull);
        for i in 0..count as i32 / 2 {
            let (f, g, p) = (id("f", 3 * i + 100), id("g", 3 * i + 101), id("p", 3 * i + 102));
            let used = ext_of(a, &[g, g]);
            let rest = a.seq_raw(used, body);
            let one = int(a, 1);
            let applied = call_of(a, f, &[one]);
            let caller = lambda(a, &[], applied);
            let rest = a.let_(LetKind::Strict, g, caller, rest);
            let result = ext_of(a, &[p, p]);
            let callee = lambda(a, &[p], result);
            body = a.let_(LetKind::Strict, f, callee, rest);
        }
        lambda(a, &[], body)
    });
    for (lowered, half) in [(&small, 500), (&large, 5_000)] {
        let done = lowered.switch_stats.splice;
        assert_eq!(done.spliced, half);
        // A body is one statement, rewritten once.
        assert_eq!(done.splice_statements, half);
        // `f_i` and `g_i`, and the calls in them.
        assert_eq!(done.splice_steps, 4 * half);
    }
}

#[test]
fn the_descents_for_function_literals_stop_at_the_last_one() {
    // `let f_i = p => { ext(() => ext(p)); ext(ext(p)); ext(ext(p)) }; let
    // g_i = () => f_i(1); ext(g_i, g_i)`. The seal reads the nodes of every
    // statement up to the last literal of the unit; the substitution those of
    // a body up to its last one, and none of a body without one.
    for literal in [true, false] {
        let [small, large] = at_two_sizes(|a, count| {
            let mut body = a.const_(C::JsNull);
            for i in 0..count as i32 {
                let (f, g, p) = (id("f", 3 * i + 100), id("g", 3 * i + 101), id("p", 3 * i + 102));
                let used = ext_of(a, &[g, g]);
                let rest = a.seq_raw(used, body);
                let one = int(a, 1);
                let applied = call_of(a, f, &[one]);
                let caller = lambda(a, &[], applied);
                let rest = a.let_(LetKind::Strict, g, caller, rest);
                let mut result = ext_of(a, &[p]);
                for _ in 0..2 {
                    let inner = ext_of(a, &[p]);
                    let effect = ext_call(a, &[inner]);
                    result = a.seq_raw(effect, result);
                }
                if literal {
                    let read = ext_of(a, &[p]);
                    let closure = lambda(a, &[], read);
                    let effect = ext_call(a, &[closure]);
                    result = a.seq_raw(effect, result);
                }
                let callee = lambda(a, &[p], result);
                body = a.let_(LetKind::Strict, f, callee, rest);
            }
            lambda(a, &[], body)
        });
        for (lowered, n) in [(&small, 1_000), (&large, 10_000)] {
            let stats = &lowered.switch_stats;
            assert_eq!(stats.splice.spliced, n);
            // The six nodes left are those after the last literal, `g_n`.
            assert_eq!(stats.sealed.seal_descended, if literal { 28 } else { 22 } * n - 6);
            assert_eq!(stats.splice.splice_descended, if literal { 3 * n } else { 0 });
        }
    }
}

#[test]
fn ten_thousand_scopes_that_splice_into_each_other_are_rewritten_once() {
    // `f_n = p => { let f_(n-1) = ...; ext(p); return f_(n-1)(p) }`, each
    // declared in the next: every statement of the bodies ends in the
    // outermost list, and is offered to the substitution once.
    let [small, large] = at_two_sizes(|a, count| {
        let mut inner = None;
        for i in 0..count as i32 {
            let (f, p) = (id("f", 2 * i + 100), id("p", 2 * i + 101));
            let body = match inner.take() {
                None => ext_of(a, &[p]),
                Some((below, function)) => {
                    let read = a.var(p);
                    let applied = call_of(a, below, &[read]);
                    let effect = ext_of(a, &[p]);
                    let rest = a.seq_raw(effect, applied);
                    a.let_(LetKind::Strict, below, function, rest)
                }
            };
            inner = Some((f, lambda(a, &[p], body)));
        }
        let (f, function) = inner.unwrap();
        let x = id("x", 1);
        let read = a.var(x);
        let applied = call_of(a, f, &[read]);
        let body = a.let_(LetKind::Strict, f, function, applied);
        lambda(a, &[x], body)
    });
    for (lowered, count) in [(&small, 1_000), (&large, 10_000)] {
        let done = lowered.switch_stats.splice;
        assert_eq!(done.spliced, count);
        // One `ext(p)` per scope, and the empty block of each declaration.
        assert_eq!(done.splice_statements, 2 * count - 1, "{done:?}");
    }
    for (lowered, n) in [(&small, 1_000), (&large, 10_000)] {
        let stats = &lowered.switch_stats;
        assert_eq!([stats.splice.splice_steps, stats.close_steps, stats.name_log_steps, stats.name_replay_steps], [2 * n + 1, 6 * n + 2, 10 * n - 1, 2 * n + 4]);
    }
}

#[test]
fn ten_thousand_arguments_that_wait_are_visited_in_linear_steps() {
    // `body_n = { let g_n = q => ext(q, q); let rec h_n = () => f_n() and f_n =
    // () => g_n(() => body_(n-1)); ext(h_n, h_n) }`: the calls below the
    // argument of `g_n` wait until the call of `f_n`, above its declaration,
    // visits its body again.
    let [small, large] = at_two_sizes(|a, count| {
        let mut body = ext_call(a, &[]);
        for i in 0..count as i32 {
            let (f, g, h, q) = (id("f", 4 * i + 100), id("g", 4 * i + 101), id("h", 4 * i + 102), id("q", 4 * i + 103));
            let closure = lambda(a, &[], body);
            let applied = call_of(a, g, &[closure]);
            let callee = lambda(a, &[], applied);
            let applied = call_of(a, f, &[]);
            let caller = lambda(a, &[], applied);
            let rest = ext_of(a, &[h, h]);
            let rest = a.letrec(&[(h, caller), (f, callee)], rest);
            let result = ext_of(a, &[q, q]);
            let function = lambda(a, &[q], result);
            body = a.let_(LetKind::Strict, g, function, rest);
        }
        lambda(a, &[], body)
    });
    let steps = [&small, &large].map(|l| (l.switch_stats.splice.splice_steps, l.switch_stats.splice.spliced));
    assert_eq!((steps[0].1, steps[1].1), (2_000, 20_000));
    assert!(steps[1].0 <= 10 * steps[0].0, "{steps:?}");
}

#[test]
fn the_splice_allocates_nothing_in_a_warm_unit() {
    // The second unit of the storage: the seal's record, the decision and the
    // substitution find every table and stack at its size. The arena's own
    // vectors are reserved, as they are the unit's.
    let mut a = LamArena::new();
    let mut body = a.const_(C::JsNull);
    for i in 0..1_000 {
        let (f, g, p, q) = (id("f", 4 * i + 100), id("g", 4 * i + 101), id("p", 4 * i + 102), id("q", 4 * i + 103));
        let used = ext_of(&mut a, &[g, g]);
        let rest = a.seq_raw(used, body);
        let args = [int(&mut a, 1), ext_call(&mut a, &[])];
        let applied = call_of(&mut a, f, &args);
        let caller = lambda(&mut a, &[], applied);
        let rest = a.let_(LetKind::Strict, g, caller, rest);
        let (test, yes, no) = (a.var(p), ext_of(&mut a, &[p, q]), ext_of(&mut a, &[q]));
        let result = a.if_raw(test, yes, no);
        let callee = lambda(&mut a, &[p, q], result);
        body = a.let_(LetKind::Strict, f, callee, rest);
    }
    let root = lambda(&mut a, &[], body);
    assert_eq!(lowered_from(&a, root).switch_stats.splice.spliced, 1_000);
    let allocations = warm_end(&a, root);
    assert_eq!(allocations[1][..3], [0; 3]);
}

/// The allocations of the seal, the decision, the substitution, the record
/// rest, the block projections and the shake of the unit `root`, twice with one storage. The unit's own
/// vectors are reserved but for the columns of its variables.
pub(super) fn warm_end(a: &LamArena, root: Lam) -> [[u64; 6]; 2] {
    use super::super::js_stmt::JsStmt;
    use super::super::{globals, names, project, rest, shake, splice};
    use crate::bir::NodeId;
    let mut storage = names::Storage::default();
    let mut js = crate::bir::j::rows::Rows::default();
    let mut allocations = [[0; 6]; 2];
    for count in &mut allocations {
        let input = bridge::import_lambda(a, root).unwrap();
        let source_root = input.root;
        let mut state = State::new(input);
        let probed = state.probe(Cx::returning(), source_root).unwrap();
        let out = state.realize(Cx::returning(), probed);
        let run = state.statements.since(Span { start: out.stmts.start, len: 0 });
        let list = state.statements.take_list(&mut state.js, &mut state.arena, run);
        let mut block = state.js.block_of(&mut state.arena, list);
        let node = NodeId(state.js.stmt_id(&state.arena, &block));
        state.arena.finish_bulk(node);
        storage.reserve_seal(&state.arena);
        let room = 2 * state.arena.nodes.len();
        let arena = &mut state.arena;
        arena.lists.reserve_test_growth(room);
        arena.free_nodes.reserve(room);
        arena.release_stack.reserve(room);
        arena.weights.reserve(room);
        arena.j_duplicable.reserve(room);
        arena.count_stack.reserve(room);
        arena.death_candidates.reserve(room);
        #[cfg(debug_assertions)]
        arena.checked_children.reserve(room);
        arena.nodes.reserve(room);
        arena.parents.reserve(room);
        arena.cold.reserve(room);
        arena.func_owners.reserve(room);
        arena.vars.funcs.reserve(room);
        arena.js_scope.as_mut().unwrap().sites.reserve(room);
        let has_rest = state.has_rest;
        let names::Storage { walk, plan, sealed, scratch, rest: rests, shake: shaken, .. } = &mut storage;
        *count = [
            allocation_counter::measure(|| splice::seal(&mut js, &mut state.arena, &mut block, plan, sealed, (&mut *walk, &mut scratch.staged))),
            allocation_counter::measure(|| plan.decide(&state.arena)),
            allocation_counter::measure(|| splice::substitute(&mut js, &mut state.arena, plan, (&mut *walk, &mut scratch.staged))),
            allocation_counter::measure(|| if has_rest {
                let fresh = rest::Fresh { idents: &mut state.idents, next_order: &mut state.next_order };
                rest::materialize(&mut js, &mut state.arena, &mut block, plan, rests, fresh, (walk, &mut scratch.staged));
            }),
            allocation_counter::measure(|| {
                let fresh = rest::Fresh { idents: &mut state.idents, next_order: &mut state.next_order };
                project::project(&mut js, &mut state.arena, plan, fresh);
            }),
            {
                globals::decide(&mut state.arena, &state.idents);
                allocation_counter::measure(|| shake::shake(&mut js, &mut state.arena, &mut block, plan, shaken))
            },
        ].map(|info| info.count_total);
        assert!(shaken.is_clear(), "the next unit has other rows");
    }
    allocations
}

/// `build` by [`rule`], and the names of its unit against the naming pass.
fn rule_and_names(build: impl Fn(&mut LamArena) -> Lam + Copy) -> (String, usize) {
    let mut a = LamArena::new();
    let root = build(&mut a);
    let (unit, root) = unit_of_function(a, root);
    names_agree(unit, root, None, false);
    rule(build)
}

/// What a call passes stands in the test of an `if` without statements, and in a
/// value that is dropped: an effect stays and runs once, and a divisor that
/// becomes a literal decides whether the division does. The builder reads both
/// purities of such a value when it applies its rules.
#[test]
fn an_argument_in_a_value_nobody_reads_keeps_its_effect() {
    use crate::lambda::lam_primitive::Primitive as P;
    for in_test in [false, true] {
        for passed in ["an effect", "a variable", "zero", "two"] {
            let build = |a: &mut LamArena| with_f_of(a, |a, _, p, q| {
                let (one, by) = (a.var(id("b", 2)), a.var(p));
                let value = a.prim_raw(P::Pdivfloat, &[one, by], LamLoc::NONE);
                let first = if in_test {
                    // Its branch is empty once the pure declaration is gone.
                    let (seven, unit, empty) = (int(a, 7), a.unit(), a.unit());
                    let branch = a.let_(LetKind::Strict, id("z", 140), seven, unit);
                    a.if_raw(value, branch, empty)
                } else {
                    value
                };
                let second = ext_of(a, &[q]);
                let body = a.seq_raw(first, second);
                lambda(a, &[p, q], body)
            }, |a, f| {
                let first = match passed {
                    "an effect" => ext_call(a, &[]),
                    "a variable" => a.var(id("a", 1)),
                    "zero" => a.const_(C::Float("0.".into())),
                    _ => a.const_(C::Float("2.".into())),
                };
                let second = int(a, 1);
                call_of(a, f, &[first, second])
            });
            let (text, spliced) = rule_and_names(build);
            assert_eq!(spliced, 1, "{in_test} {passed}: {text}");
            assert_eq!(text.matches("ext()").count(), usize::from(passed == "an effect"), "{in_test} {passed}: {text}");
        }
    }
}

/// Neither the shake nor the splice asks of each level of a nest what is below
/// it, though no compound statement's row says it: on both implementations, a
/// nest of `if`s around a call that is spliced, in a function and at the top.
#[test]
fn ten_thousand_nested_statements_are_read_a_few_times_each() {
    let run = |count: usize| {
        let mut a = LamArena::new();
        let nest = |a: &mut LamArena, mut inner: Lam, end: fn(&mut LamArena) -> Lam| {
            for _ in 0..count {
                let (test, other) = (a.var(Ident::new("ext", 13, IdentFlags::NONE)), end(a));
                inner = a.if_raw(test, inner, other);
            }
            inner
        };
        let function = with_f(&mut a, |a, f| {
            let called = f_of_a_and_one(a, f);
            nest(a, called, |a| int(a, 2))
        });
        let effect = ext_call(&mut a, &[]);
        let top = nest(&mut a, effect, |a| a.unit());
        let run = id("run", 9);
        let end = export_of(&mut a, run);
        let rest = a.seq_raw(top, end);
        let body = a.let_(LetKind::Strict, run, function, rest);
        let global = js_global(&mut a, "globalThis");
        let value = member(&mut a, global, "ext");
        let root = a.let_(LetKind::Strict, Ident::new("ext", 13, IdentFlags::NONE), value, body);
        let input = || bridge::import_for_lowering(&a, root).unwrap();
        let rows = lower(input(), None, false).unwrap();
        assert_eq!(rows.switch_stats.splice.spliced, 1);
        let allocator = oxc_allocator::Allocator::default();
        let js = super::super::js_oxc::Oxc::new(&allocator, Default::default());
        let oxc = lower_on(js, input(), Options::default()).unwrap();
        assert_eq!(oxc.switch_stats.splice.spliced, 1);
        [rows.js.steps, oxc.js.b.steps]
    };
    let (small, large) = (run(1_000), run(10_000));
    for (name, small, large) in [("rows", small[0], large[0]), ("oxc", small[1], large[1])] {
        println!("{name}: {small} {large}");
        assert!(large <= 10 * small + 100, "{name}: {small} {large}");
    }
}
