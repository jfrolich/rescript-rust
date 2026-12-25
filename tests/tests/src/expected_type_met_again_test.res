open Mocha
open Test_utils

// The arms before the last one unify the same abbreviation again and again, which
// links its expansion to another use of it. The expected type of the last arm is
// still `result` or `box`, not the later type that owns the name.
module Lib = Expected_type_met_again_lib

type outcome<'a> = result<'a, int>
type box<'a, 'b> = {value: 'a, size: 'b}
type sized<'a> = box<'a, int>
type item = A(int, int) | B
type laterVariant<'a> = Ok('a)
type laterRecord<'a> = {value: 'a, size: int}

let failed: int => outcome<'a> = size => Error(size)
let count = (size): outcome<int> => size > 5 ? Ok(size) : Error(size)
let sized = (size): sized<int> => {value: size, size}

let constructor = v =>
  switch v {
  | 5 => failed(v)
  | 1 =>
    if v == 3 {
      failed(v)
    } else {
      switch count(v) {
      | Ok(x) => Ok(A(x, x))
      | Error(x) => Error(x)
      }
    }
  | _ => Ok(B)
  }

let field = v =>
  switch v {
  | 5 => sized(v)
  | 1 =>
    if v == 3 {
      sized(v)
    } else {
      switch sized(v) {
      | {size: x} => {value: 7, size: x}
      }
    }
  | _ => {value: 8, size: v}
  }

let ofUnit = v =>
  switch v {
  | 5 => Lib.outcome(v)
  | 1 =>
    if v == 3 {
      Lib.outcome(v)
    } else {
      switch Lib.count(v) {
      | Ok(x) => Ok(A(x, x))
      | Error(x) => Error(x)
      }
    }
  | _ => Ok(B)
  }

let ofUnitTwice = v =>
  switch v {
  | 5 => Lib.again(v)
  | 1 =>
    if v == 3 {
      Lib.again(v)
    } else {
      switch Lib.countAgain(v) {
      | Ok(x) => Ok(A(x, x))
      | Error(x) => Error(x)
      }
    }
  | _ => Ok(B)
  }

let fieldOfUnit = v =>
  switch v {
  | 5 => Lib.sized(v)
  | 1 =>
    if v == 3 {
      Lib.sized(v)
    } else {
      switch Lib.sized(v) {
      | {size: x} => {value: 7, size: x}
      }
    }
  | _ => {value: 8, size: v}
  }

describe(__MODULE__, () => {
  test("a constructor", () => {
    eq(__LOC__, constructor(1), Error(1))
    eq(__LOC__, constructor(2), Ok(B))
    eq(__LOC__, ofUnit(5), Error(5))
    eq(__LOC__, ofUnitTwice(2), Ok(B))
  })
  test("a field", () => {
    eq(__LOC__, field(1).value, 7)
    eq(__LOC__, fieldOfUnit(2).value, 8)
  })
})
