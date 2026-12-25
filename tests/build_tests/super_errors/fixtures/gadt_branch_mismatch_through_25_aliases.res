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
type b25 = int
type b24 = b25
type b23 = b24
type b22 = b23
type b21 = b22
type b20 = b21
type b19 = b20
type b18 = b19
type b17 = b18
type b16 = b17
type b15 = b16
type b14 = b15
type b13 = b14
type b12 = b13
type b11 = b12
type b10 = b11
type b9 = b10
type b8 = b9
type b7 = b8
type b6 = b7
type b5 = b6
type b4 = b5
type b3 = b4
type b2 = b3
type b1 = b2
type b0 = b1

let apply = (type a, w: w<a>, x: b0): a =>
  switch w {
  | Int => x
  | Str => x
  }
