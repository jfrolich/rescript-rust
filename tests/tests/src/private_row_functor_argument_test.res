open Mocha
open Test_utils

module Arg = {
  type u = int
}

module Use = (
  M: {
    module Make: (X: {type u}) => {
      type t = private [> #a]
      let v: t
    }
  },
) => {
  module R = M.Make(Arg)
  let widen = (x: R.t) => (x :> [> #a])
  let value = R.v
  let isA = () =>
    switch widen(R.v) {
    | #a => true
    | _ => false
    }
}

// The argument has no name, and `widen` has a type of it. Only what the
// signature shows leaves the module.
module Hidden: {
  let isA: unit => bool
} = Use({
  module Make = (X: {type u}) => {
    type t = [#a | #b(string)]
    let v: t = #b("payload")
  }
})

let local = {
  module Local = Use({
    module Make = (X: {type u}) => {
      type t = [#a]
      let v: t = #a
    }
  })
  Local.isA()
}

// A value whose type names the functor's parameter, which is gone.
let widened = {
  module Local = Use({
    module Make = (X: {type u}) => {
      type t = [#a | #b(string)]
      let v: t = #b("widened")
    }
  })
  Local.widen(Local.value)
}

// The private type is the argument's own here, not one of a functor in it.
module Plain = (
  M: {
    type t = private [> #a]
    let v: t
  },
) => {
  let get = () => (M.v :> [> #a])
}

let plain = {
  module Local = Plain({
    type t = [#a | #c(int)]
    let v: t = #c(3)
  })
  Local.get()
}

module Outer = {
  module Local = Plain({
    type t = [#a]
    let v: t = #a
  })
  let inner = Local.get()
}

include Plain({
  type t = [#a | #d]
  let v: t = #d
})

let both = {
  module First = Plain({
    type t = [#a | #c(int)]
    let v: t = #c(1)
  })
  module Second = Plain({
    type t = [#a | #c(int)]
    let v: t = #c(2)
  })
  (First.get(), Second.get())
}

describe("Private_row_functor_argument", () => {
  test("a functor whose argument is written in place", () => {
    eq(__LOC__, Hidden.isA(), false)
    eq(__LOC__, local, true)
  })
  test("a value that keeps a type of the argument", () => {
    let show = value => value->Obj.magic->JSON.stringifyAny
    eq(__LOC__, show(widened), Some(`{"NAME":"b","VAL":"widened"}`))
    eq(__LOC__, show(plain), Some(`{"NAME":"c","VAL":3}`))
    eq(__LOC__, show(Outer.inner), Some(`"a"`))
    eq(__LOC__, show(get()), Some(`"d"`))
    eq(__LOC__, show(both), Some(`[{"NAME":"c","VAL":1},{"NAME":"c","VAL":2}]`))
  })
})
