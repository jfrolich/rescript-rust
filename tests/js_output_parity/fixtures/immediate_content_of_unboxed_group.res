type rec a = A | B 
@unboxed and c = C(a) 
@unboxed and d = {c: c} and e = d 
@unboxed and f = F(e) and g = array<f>
let eq = (x: f, y: f) => x == y
let cmp = (x: e, y: e) => x < y
let cd = (x: d, y: d) => compare(x, y)
let cc = (x: c, y: c) => max(x, y)
@unboxed type rec self = Self(option<self>)
let s1 = (x: self, y: self) => x == y
@unboxed type rec loop = L(l2) 
@unboxed and l2 = M(array<loop>)
let s2 = (x: loop, y: loop) => x == y
@unboxed type pv = PV([#a | #b])
let s3 = (x: pv, y: pv) => x == y
@unboxed type pw = PW([#a | #b(int)])
let s4 = (x: pw, y: pw) => x == y
type abs
@unboxed type pa = PA(abs)
let s5 = (x: pa, y: pa) => x == y
@unboxed type un = UN(unit)
let s6 = (x: un, y: un) => x == y
@unboxed type rr = RR({x: a})
let s7 = (x: rr, y: rr) => x == y
@unboxed type two = T1(bool) | T2(string)
let s8 = (x: two, y: two) => x == y
