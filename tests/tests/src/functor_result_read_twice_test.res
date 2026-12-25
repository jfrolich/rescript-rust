open Mocha
open Test_utils

module R = Functor_result_read_twice

let asH = (x: R.N.box<R.N.k>): R.H.box<R.H.k> => x
let asN = (x: R.H.box<R.H.k>): R.N.box<R.N.k> => x
let sealed = (x: R.N.sealed<R.N.k>): R.H.sealed<R.H.k> => x

describe(__MODULE__, () => {
  test("a result and a module declared with its module type are one type", () => {
    eq(__LOC__, asH(R.N.box(R.H.key("a"))), {inside: R.N.Key("a")})
    eq(__LOC__, asN(R.H.box(R.N.key("b"))).inside, R.H.Key("b"))
    eq(__LOC__, [asH(R.N.box(R.N.key("c"))), R.H.box(R.H.key("c"))]->Array.length, 2)
  })
})
