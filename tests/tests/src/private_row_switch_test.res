// A private open row can hold a tag its type does not name: a switch over the
// named tags throws for it and does not take the last case.
@@warning("-8")

open Mocha
open Test_utils

module type S = {
  type t = private [> #A | #B(int)]
  let v: t
}

module Matcher = (S: S) => {
  let run = () =>
    switch (S.v, 1) {
    | (#A, _) => 1
    | (#B(n), _) => n
    }
}

let ofUnit = (value: Private_row_module.t) =>
  switch value {
  | #A => 1
  | #B(n) => n
  }

let nested = (value: option<Private_row_module.t>) =>
  switch value {
  | Some(#A) => 1
  | Some(#B(n)) => n
  | None => 0
  }

let throws = f =>
  switch f() {
  | _ => false
  | exception Match_failure(_) => true
  }

module Hidden = Matcher(Private_row_module.M_hidden)

describe(__MODULE__, () => {
  test("a named tag takes its case", () => {
    eq(__LOC__, ofUnit(Private_row_module.a), 1)
    eq(__LOC__, ofUnit(Private_row_module.b), 2)
    eq(__LOC__, nested(Some(Private_row_module.b)), 2)
  })
  test("another tag takes none", () => {
    eq(__LOC__, throws(() => ofUnit(Private_row_module.c)), true)
    eq(__LOC__, throws(() => nested(Some(Private_row_module.c))), true)
    eq(__LOC__, throws(Hidden.run), true)
  })
})
