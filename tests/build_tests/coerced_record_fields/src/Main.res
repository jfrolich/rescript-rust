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
// Read by position, without a name: `f` is at 1 in the type, second is `g`.
external asPair: Exported.large => (option<int>, int => int) = "%identity"
external second: (('a, 'b)) => 'b = "%field1"
let atPosition = second(asPair(Exported.large))
let callAtPosition = x => atPosition(x)
// The inline record of a constructor.
let inline = (x, y) => {
  let v: Exported.variant = A({a: x, b: y})
  switch (v :> Exported.variantTurned) { | A({b}) => b | B({b}) => b | C(n) => n }
}
let inlineLiteral = (x, y) => switch (Exported.A({a: x, b: y}) :> Exported.variantTurned) { | A({b}) => b | B({b}) => b | C(n) => n }
let inlineConstant = () => {
  let v: Exported.variant = B({a: 10, b: 20})
  switch (v :> Exported.variantTurned) { | A({b}) => b | B({b}) => b | C(n) => n }
}
let inlineExported = () => switch (Exported.variant :> Exported.variantTurned) { | A({b}) => b | B({b}) => b | C(n) => n }
// The coercion is here and the `switch` in the other unit.
let inlineInOtherUnit = (x, y) => Exported.readB((Exported.A({a: x, b: y}) :> Exported.variantTurned))
let inlineBound = (x, y) => {
  let v: Exported.variant = A({a: x, b: y})
  switch (v :> Exported.variantTurned) { | A(r) => { log(r.a); r.b } | B(_) | C(_) => 0 }
}
type mutableVariant = M({mutable a: int, b: int}) | N(int)
type mutableVariantTurned = M({b: int, mutable a: int}) | N(int)
let inlineWritten = (x, y) => {
  let v = M({a: x, b: y})
  switch (v :> mutableVariantTurned) { | M(r) => r.a = r.a + 1 | N(_) => () }
  switch v { | M({a, b}) => a * 100 + b | N(n) => n }
}
// The record is declared, because it escapes: its fields are variables of their own.
let declared = (x, y) => { let r: t = {a: called(0, x), b: called(0, y)}; log(r); (r :> u).b }
let largeDeclared = (x, y) => { let r: large = {a: called(0, x), b: called(0, y)}; log(r); let s = (r :> largeTurned); (s.o, s.b, r.p) }
let constantDeclared = () => { let r: t = {a: 10, b: 20}; log(r); (r :> u).b }
let largeConstantDeclared = () => { let r: large = {a: 10, b: 20}; log(r); let s = (r :> largeTurned); (s.o, s.b, r.p) }
// The fields are bound in the order of the type.
let seen = []
let see = x => { seen->Array.push(x); x }
let largeOrder = (x, y) => { let param: large = {b: see(y), a: see(x)}; let {?p, a, b} = param; (p, a, b) }
// Two patterns take one record apart: the first variable of a field is the last one.
let largeTwoPatterns = (x, y) => { let param: large = {a: see(x), b: see(y)}; let {b} = param; let {b: c, a} = (param :> largeSwapped); (b, c, a) }
let largeSamePattern = (x, y) => { let param: large = {a: see(x), b: see(y)}; let {b} = param; let {b: c, a} = param; (b, c, a) }
let largeUnwrittenPatterns = (x, y) => { let param: large = {a: see(x), b: see(y)}; let {?o} = param; let {?p, a} = (param :> largeSwapped); (o, p, a) }
// A record that is cast to a module type with its values in another order.
module type M = { let a: int; let b: int }
external asModule: u => module(M) = "%identity"
let castLiteral = (x, y) => { module X = unpack(asModule({b: y, a: x})); X.b }
let castDeclared = (x, y) => { let r: u = {b: called(0, y), a: called(0, x)}; log(r); module X = unpack(asModule(r)); X.b }
