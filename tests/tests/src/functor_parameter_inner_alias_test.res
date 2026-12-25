open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a module below an alias of the parameter", () =>
    eq(
      __LOC__,
      [
        Functor_parameter_inner_alias.Made.Q.v,
        Functor_parameter_inner_alias.Made.Typed.Q.v,
        Functor_parameter_inner_alias.Made.Deep.w,
        Functor_parameter_inner_alias.Made.inside,
      ],
      ["al", "al", "deep", "alaldeep"],
    )
  )
})
