// A call has the arguments as written, however many the callee takes. The
// arity decides only whether a function that makes one call is that callee.
let same = (x, y) => Callee.big(x, y)
let stepped = x => Callee.steps(x)
let both = (x, y) => (Obj.magic(Callee.steps): (int, int) => unit)(x, y)
let swapped = (y, x) => Callee.big(x, y)
let bound = {
  let z = Callee.big
  (x, y) => z(x, y)
}
let more = (Obj.magic(Callee.one): (int, int) => unit)(1, 2)
let fewer = (Obj.magic(Callee.big): int => int)(1)
let wrapped = x => (Obj.magic(Callee.big): int => int)(x)
let local = {
  let f = (x, y) => {
    Callee.log(x)
    Callee.log(y)
    Callee.log(x)
    Callee.log(y)
    Callee.log(x)
    x + y
  }
  ((Obj.magic(f): int => int)(1), (Obj.magic(f): (int, int, int) => int)(1, 2, 3), f(1, 2))
}
module Alias = Callee.Functor
module Again = (X: {let a: int}) => Callee.Functor(X)
module Coerced: (X: {let a: int; let z: int}) => {let b: int} = Callee.Functor
module Pair = (X: {let a: int}, Y: {let c: int}) => Callee.Two(X, Y)
@val external see: 'a => unit = "console.log"
let unit = () => (Obj.magic(see): (int, int) => unit)(1, 2)
let results = (f: int => (int, int) => int, x) => (f(x)(1, 2), y => f(x)(x, y), (y, z) => f(x)(y, z))
let chain = (f, g) => (y, z) => (g ? f(1) : f(2))(y, z)
