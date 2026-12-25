// Every function returns a field that it names; none depends on where the types
// have it. `x` is `a`, `y` is `b`.
@val external log: 'a => unit = "log"
type t = {a: int, b: int}
type u = {b: int, a: int}
type mt = {mutable a: int, b: int}
type mu = {b: int, mutable a: int}
type large = {o?: int, a: int, p?: int, b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
type largeTurned = {b: int, o?: int, p?: int, a: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
type ml = {o?: int, mutable a: int, p?: int, b: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
type mlTurned = {b: int, o?: int, p?: int, mutable a: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
type renamed = {@as("x-a") a: int, @as("x-b") b: int}
type renamedTurned = {@as("x-b") b: int, @as("x-a") a: int}

let literal = (x, y) => ({a: x, b: y}: t :> u).b
let local = (x, y) => { let r: t = {a: x, b: y}; (r :> u).b }
let called = (x, y) => { let r: t = {a: x, b: y}; log(r); (r :> u).b }
let constant = () => { let r: t = {a: 10, b: 20}; (r :> u).b }
let pattern = (x, y) => { let r: t = {a: x, b: y}; let {b} = (r :> u); b }
let named = () => { let param: t = {a: log(10)->(_ => 10), b: log(20)->(_ => 20)}; let {b, a} = (param :> u); (a, b) }
let runtimeNames = (x, y) => { let r: renamed = {a: x, b: y}; (r :> renamedTurned).b }
let read = (x, y) => { let r: mt = {a: x, b: y}; r.a = r.a + 1; (r :> u).b }
let written = (x, y) => { let r: mt = {a: x, b: y}; let s = (r :> mu); s.a = s.a + 1; r.a = r.a + 1; s.a * 100 + s.b }
let largeLocal = (x, y) => { let r: large = {a: x, b: y}; (r :> largeTurned).b }
let largeLiteral = (x, y) => ({a: x, b: y}: large :> largeTurned).b
let largeMissing = (x, y) => { let r: large = {a: x, b: y}; let s = (r :> largeTurned); (s.o, s.p) }
// `o` and `p` are at one position, `b` at two.
type largeSwapped = {p?: int, a: int, o?: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int, b: int}
let largeTwoUnwritten = (x, y) => { let param: large = {a: x, b: y}; let o = param.o; let p = (param :> largeSwapped).p; let a = param.a; (o, p, a) }
let largeTwoPositions = (x, y) => { let param: large = {a: x, b: y}; let b = param.b; let c = (param :> largeSwapped).b; let a = param.a; (b, c, a) }
let largeRead = (x, y) => { let r: ml = {a: x, b: y}; r.a = r.a + 1; let s = (r :> largeTurned); log(s.o); s.a + s.b }
let largeWritten = (x, y) => { let r: ml = {a: x, b: y}; let s = (r :> mlTurned); s.a = s.a + 1; r.a + s.b }
// The arity of a function in a record of another unit.
let smallF = (Exported.small :> Exported.smallTurned).f
let callSmallF = x => smallF(x)
let smallG = (Exported.small :> Exported.smallTurned).g
let callSmallG = (x, y) => smallG(x, y)
let largeF = (Exported.large :> Exported.largeTurned).f
let callLargeF = x => largeF(x)
let largeG = (Exported.large :> Exported.largeTurned).g
let callLargeG = (x, y) => largeG(x, y)
