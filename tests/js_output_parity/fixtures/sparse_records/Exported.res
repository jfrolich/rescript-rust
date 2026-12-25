// Records of 18 to 24 fields whose literals omit some. `Reads`, `Reexported`
// and `ThroughReexport` know the arity of a function in one by its place in the type.
@val external ext: 'a => unit = "ext"
let f = (x: int) => { ext(x); ext(x); ext(x); ext(x); ext(1); x }
let g = (x: int, y: int) => { ext(x); ext(y); ext(x); ext(y); ext(2); x }
let h = (x: int, y: int, z: int) => { ext(x); ext(y); ext(z); ext(y); ext(3); x }
type spread = {before: int => int, a0?: int, a1?: int, a2?: int, a3?: int, a4?: int, a5?: int, a6?: int, a7?: int, a8?: int, between: (int, int) => int, b0?: int, b1?: int, b2?: int, b3?: int, b4?: int, b5?: int, b6?: int, b7?: int, b8?: int, after: (int, int, int) => int}
let spread: spread = {before: f, between: g, after: h}
type nineteen = {o?: int, f: int => int, g: (int, int) => int, c0?: int, c1?: int, c2?: int, c3?: int, c4?: int, c5?: int, c6?: int, c7?: int, c8?: int, c9?: int, c10?: int, c11?: int, c12?: int, c13?: int, c14?: int, c15?: int}
let nineteen: nineteen = {f, g}
type twenty = {o?: int, f: int => int, g: (int, int) => int, c0?: int, c1?: int, c2?: int, c3?: int, c4?: int, c5?: int, c6?: int, c7?: int, c8?: int, c9?: int, c10?: int, c11?: int, c12?: int, c13?: int, c14?: int, c15?: int, c16?: int}
let twenty: twenty = {f, g}
type renamed = {o?: int, @as("run") f: int => int, @as("go") g: (int, int) => int, d0?: int, d1?: int, d2?: int, d3?: int, d4?: int, d5?: int, d6?: int, d7?: int, d8?: int, d9?: int, d10?: int, d11?: int, d12?: int, d13?: int, d14?: int, d15?: int, d16?: int, d17?: int, d18?: int, d19?: int}
let renamed: renamed = {f, g}
type optional = {o?: int, f?: int => int, g?: (int, int) => int, n?: int, e0?: int, e1?: int, e2?: int, e3?: int, e4?: int, e5?: int, e6?: int, e7?: int, e8?: int, e9?: int, e10?: int, e11?: int, e12?: int, e13?: int, e14?: int, e15?: int, e16?: int, e17?: int, e18?: int, e19?: int}
let optional: optional = {f, g}
let none: optional = {f, g: ?None}
type outer = {o?: int, inner: twenty, call: int => int, i0?: int, i1?: int, i2?: int, i3?: int, i4?: int, i5?: int, i6?: int, i7?: int, i8?: int, i9?: int, i10?: int, i11?: int, i12?: int, i13?: int, i14?: int, i15?: int, i16?: int, i17?: int, i18?: int, i19?: int}
let outer: outer = {inner: {f, g}, call: f}
type literal = {o?: int, f: int => int, g: (int, int) => int, l0?: int, l1?: int, l2?: int, l3?: int, l4?: int, l5?: int, l6?: int, l7?: int, l8?: int, l9?: int, l10?: int, l11?: int, l12?: int, l13?: int, l14?: int, l15?: int, l16?: int, l17?: int, l18?: int, l19?: int}
let literal: literal = {f: x => { ext(x); x + 1 }, g: (x, y) => { ext(y); x + y }}
type inline = | A({o?: int, f: int => int, g: (int, int) => int, m0?: int, m1?: int, m2?: int, m3?: int, m4?: int, m5?: int, m6?: int, m7?: int, m8?: int, m9?: int, m10?: int, m11?: int, m12?: int, m13?: int, m14?: int, m15?: int, m16?: int, m17?: int, m18?: int, m19?: int}) | B(int)
let inline = A({f, g})
type changing = {o?: int, mutable f: int => int, g: (int, int) => int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int, n18?: int, n19?: int}
let changing: changing = {f, g}
module Inside = { let record: twenty = {f, g} }
let alias = twenty
