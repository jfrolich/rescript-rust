open Mocha
open Test_utils

// A type of the program can have the name of a predefined type. Which
// comparison it gets, and whether its values can be `undefined`, depends on
// the type and not on its name.
let equalInt = (type int, x: int, y: int) => x == y
let equalFloat = (type float, x: float, y: float) => x == y
let equalBool = (type bool, x: bool, y: bool) => (x == y, x != y)
let equalBigint = (type bigint, x: bigint, y: bigint) => x == y
let indexOf = (type string, xs: array<string>, x: string) => xs->Array.findIndex(y => y == x)
let callUnit = (type unit, k: int => unit) => k(2)

type rec result = | @as(undefined) Pending | Ok(int)
let describeResult = x =>
  switch Some(x) {
  | None => "none"
  | Some(Pending) => "pending"
  | Some(Ok(_)) => "ok"
  }

module Submodule = {
  type array<'a> = | @as(undefined) Empty | Full('a)
}
let describeArray = (x: Submodule.array<int>) =>
  switch Some(x) {
  | None => "none"
  | Some(Empty) => "empty"
  | Some(Full(_)) => "full"
  }

module Functor = (X: {
  type t
}) => {
  type promise = | @as(undefined) Never | Later(X.t)
  let wrap = (x: promise) => Some(x)
}
module Applied = Functor({
  type t = int
})

// Called through a reference, so that no call is inlined.
let unitCaller = ref(callUnit)
let resultReader = ref(describeResult)
let arrayReader = ref(describeArray)

describe(__MODULE__, () => {
  test("comparison", () => {
    eq(__LOC__, equalInt([1], [1]), true)
    eq(__LOC__, equalFloat([1], [1]), true)
    eq(__LOC__, equalBool([1], [1]), (true, false))
    eq(__LOC__, equalBigint([1], [1]), true)
    eq(__LOC__, indexOf([[1], [2]], [2]), 1)
  })
  test("a function whose result type is called unit", () => {
    eq(__LOC__, unitCaller.contents(x => x + 1), 3)
  })
  test("option of a value that is undefined", () => {
    eq(__LOC__, resultReader.contents(Pending), "pending")
    eq(__LOC__, resultReader.contents(Ok(1)), "ok")
    eq(__LOC__, arrayReader.contents(Empty), "empty")
    eq(__LOC__, Applied.wrap(Never) == None, false)
  })
})
