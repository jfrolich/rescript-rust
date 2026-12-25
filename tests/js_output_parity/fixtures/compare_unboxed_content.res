type e = A | B
type big = L(int) | M
@unboxed type t<'a> = {x: 'a}
@unboxed type c<'a> = K('a)
@unboxed type viaRecord = {y: t<e>}
@unboxed type viaConstructor = V(c<t<e>>)
@unboxed type pointer = {z: t<big>}
type abbreviated = t<e>
@unboxed type viaAbbreviation = {w: abbreviated}
let a = (p: viaRecord, q) => p == q
let b = (p: viaConstructor, q) => p == q
let c = (p: pointer, q) => p == q
let d = (p: viaAbbreviation, q) => p == q
let e = (p: viaRecord, q) => p < q
