open Mocha
open Test_utils

module A = Opened_functor
module B = Opened_functor_user

// The type of the user's module is the one of the same application here.
module N = A.G(B.X)
let sameThere = (x: B.M.Again.r): N.r => x
let included: N.r = B.Incl.one
module OwnG = A.G(A.Own)
let own: OwnG.r = B.O.one
let ownNamed: OwnG.r = B.O.Named.one

describe(__MODULE__, () => {
  test("a functor applied through an open", () => {
    eq(__LOC__, (sameThere(B.M.one).h, B.sameHere(B.M.one).h, included.h), (3, 3, 3))
    eq(__LOC__, (B.I.one.h, B.C.one.h, B.T.one.h, B.Applied.R.one.h), (3, 3, 3, 3))
    eq(__LOC__, (B.Unnamed.one.h, B.inFunction()), (5, 3))
    eq(__LOC__, (own.h, ownNamed.h), ("own", "own"))
  })

  test("the opened module is found by its path", () => {
    open Opened_functor_by_path
    eq(__LOC__, (LaterName.one.h, InUnit.one.h, OfResult.one.h), (3, 3, 3))
    eq(__LOC__, (OfParameter.one.h, TwoOpens.one.h, TwoOpens.mine.g), (3, 3, 4))
  })
})
