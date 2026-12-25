// A type abbreviation is expanded to its end, however long its chain of
// aliases, as in OCaml.

module Function20 = {
  type f20 = int => int
  type f19 = f20
  type f18 = f19
  type f17 = f18
  type f16 = f17
  type f15 = f16
  type f14 = f15
  type f13 = f14
  type f12 = f13
  type f11 = f12
  type f10 = f11
  type f9 = f10
  type f8 = f9
  type f7 = f8
  type f6 = f7
  type f5 = f6
  type f4 = f5
  type f3 = f4
  type f2 = f3
  type f1 = f2
  type f0 = f1
  let g: f0 = x => x + 1
  let y = g(1)
}

module Function40 = {
  type f40 = int => int
  type f39 = f40
  type f38 = f39
  type f37 = f38
  type f36 = f37
  type f35 = f36
  type f34 = f35
  type f33 = f34
  type f32 = f33
  type f31 = f32
  type f30 = f31
  type f29 = f30
  type f28 = f29
  type f27 = f28
  type f26 = f27
  type f25 = f26
  type f24 = f25
  type f23 = f24
  type f22 = f23
  type f21 = f22
  type f20 = f21
  type f19 = f20
  type f18 = f19
  type f17 = f18
  type f16 = f17
  type f15 = f16
  type f14 = f15
  type f13 = f14
  type f12 = f13
  type f11 = f12
  type f10 = f11
  type f9 = f10
  type f8 = f9
  type f7 = f8
  type f6 = f7
  type f5 = f6
  type f4 = f5
  type f3 = f4
  type f2 = f3
  type f1 = f2
  type f0 = f1
  let g: f0 = x => x + 1
  let y = g(1)
}

module Object30 = {
  type o30 = {"a": int}
  type o29 = o30
  type o28 = o29
  type o27 = o28
  type o26 = o27
  type o25 = o26
  type o24 = o25
  type o23 = o24
  type o22 = o23
  type o21 = o22
  type o20 = o21
  type o19 = o20
  type o18 = o19
  type o17 = o18
  type o16 = o17
  type o15 = o16
  type o14 = o15
  type o13 = o14
  type o12 = o13
  type o11 = o12
  type o10 = o11
  type o9 = o10
  type o8 = o9
  type o7 = o8
  type o6 = o7
  type o5 = o6
  type o4 = o5
  type o3 = o4
  type o2 = o3
  type o1 = o2
  type o0 = o1
  let o: o0 = {"a": 1}
  let a = o["a"]
}

module Gadt25 = {
  type f25 = int => int
  type f24 = f25
  type f23 = f24
  type f22 = f23
  type f21 = f22
  type f20 = f21
  type f19 = f20
  type f18 = f19
  type f17 = f18
  type f16 = f17
  type f15 = f16
  type f14 = f15
  type f13 = f14
  type f12 = f13
  type f11 = f12
  type f10 = f11
  type f9 = f10
  type f8 = f9
  type f7 = f8
  type f6 = f7
  type f5 = f6
  type f4 = f5
  type f3 = f4
  type f2 = f3
  type f1 = f2
  type f0 = f1
  type rec w<_> = Int: w<int> | Str: w<string>
  let g: f0 = x => x + 1

  let apply = (type a, w: w<a>, v: a): a =>
    switch w {
    | Int => g(v)
    | Str => v
    }

  let y = apply(Int, 1)
}
