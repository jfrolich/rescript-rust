// The variables a dict pattern binds: both sides of an or-pattern bind the
// same one, and a module exports those of its lets.
open Mocha
open Test_utils

let first = (x: dict<int>) =>
  switch x {
  | dict{"a": n} | dict{"b": n} => n + 1
  | _ => 0
  }

let alias = (x: dict<int>) =>
  switch x {
  | dict{"a": 1 as n} | dict{"b": n} => n + 1
  | _ => 0
  }

let nested = (x: (dict<int>, int)) =>
  switch x {
  | (dict{"a": n}, 1) | (dict{"b": n}, _) => n + 1
  | _ => 0
  }

module M = {
  let source = dict{"a": 5}
  let dict{"a": ?a} = source
}

describe(__MODULE__, () => {
  test("both sides of an or-pattern bind the variable", () => {
    eq(__LOC__, 2, first(dict{"a": 1}))
    eq(__LOC__, 3, first(dict{"b": 2}))
    eq(__LOC__, 0, first(dict{}))
    eq(__LOC__, 2, alias(dict{"a": 1}))
    eq(__LOC__, 4, alias(dict{"a": 2, "b": 3}))
    eq(__LOC__, 8, nested((dict{"a": 6, "b": 7}, 2)))
  })
  test("a module exports what a dict pattern binds", () => {
    eq(__LOC__, Some(5), M.a)
  })
})
