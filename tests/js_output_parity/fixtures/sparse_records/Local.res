// A local record of 20 or more fields that is taken apart: a read or a write
// names the place of a field in the type, also of one the literal omits.
@val external ext: 'a => unit = "ext"
type t = {o?: int, mutable a: int, z?: int, mutable b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int, n18?: int, n19?: int}
let one = (x, y) => { let r: t = {a: x, b: y}; r.a = r.a + 1; ext(r.a); r.b }
let two = (x, y) => { let r: t = {a: x, b: y}; r.b = r.b + 1; r.a * 10 + r.b }
let three = (x, y) => { let r: t = {a: x, b: y}; ext(r.z); ext(r.o); r.a + y }
let four = (x, y) => { let r: t = {o: x, a: y, b: 1}; r.b = 5; ext(r.o); r.a }
type u = {mutable p?: int, q: int, m0?: int, m1?: int, m2?: int, m3?: int, m4?: int, m5?: int, m6?: int, m7?: int, m8?: int, m9?: int, m10?: int, m11?: int, m12?: int, m13?: int, m14?: int, m15?: int, m16?: int, m17?: int, m18?: int, m19?: int}
let five = (x) => { let r: u = {q: x}; r.p = Some(3); ext(r.p); r.q }
let six = (x) => { let r: u = {q: x}; ext(r.p); r.q }
type v = {o?: int, mutable a: int, b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int, n18?: int, n19?: int}
// `a` stands at 1 in the type and at 0 in the block, `b` at 1 in the block.
let shifted = (x, y) => { let r: v = {a: x, b: y}; r.a = r.a + 1; r.a }
let effects = (x) => { let r: v = {b: {ext("b"); x}, a: {ext("a"); 2}}; r.a = 3; r.a }
let onlyWritten = (x) => { let r: v = {a: x, b: 2}; r.a = {ext("w"); 3}; x }
let nothing = () => { let r: u = {q: 1, p: ?None}; r.p = Some(2); ext(r.p) }
let late = (x) => { let r: v = {a: x, b: 2}; () => { r.a = r.a + 1; ext(r.n0); r.a } }
// Fields that are not written, read without a name: each has a variable with
// its own name.
type w = {o?: int, mutable a: int, p?: int, b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int}
external asPair: w => (option<int>, int, option<int>) = "%identity"
let cast = x => { let r: w = {a: x, b: 2}; r.a = 3; let (u, _, w) = asPair(r); ext(u); w }
let namedThenCast = x => { let r: w = {a: x, b: 2}; r.a = 3; ext(r.o); let (u, _, w) = asPair(r); ext(u); w }
// A block named `param` whose fields are bound one by one.
type fixed = {o?: int, a: int, p?: int, b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
let named = () => { let param: fixed = {a: {ext(1); 1}, b: {ext(2); 2}}; let {a, b, ?o, ?n3} = param; ext((a, b, o, n3)) }
