open Mocha
open Test_utils

// Which module a value is found in. The names are those of
// enclosing_name_lib.res; a wrong lookup gives "wrong", without an error.
describe(__MODULE__, () => {
  test("through an include", () => {
    eq(__LOC__, Enclosing_name_include.Al.v, "lib")
    eq(__LOC__, Enclosing_name_include.Near.l, "loc")
    eq(__LOC__, Enclosing_name_include.Y.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_include.Y.Deep.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_include.Y.Deep.Near.l, "loc")
  })
  test("through an include of a deeper module", () => {
    eq(__LOC__, Enclosing_name_include_deep.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_include_deep.Near.l, "loc")
    eq(__LOC__, Enclosing_name_include_deep.Deep.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_include_deep.Deep.Near.l, "loc")
  })
  test("through an open and an include", () => {
    eq(__LOC__, Enclosing_name_open.Al.v, "lib")
    eq(__LOC__, Enclosing_name_open.Y.Deep.Near.l, "loc")
  })
  test("through an alias, a functor and module types", () => {
    eq(__LOC__, Enclosing_name_alias.Z.Al.v, "lib")
    eq(__LOC__, Enclosing_name_alias.Z.Y.Deep.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_alias.Z.Y.q, Enclosing_name_lib.W.Q(3))
    eq(__LOC__, Enclosing_name_alias.Made.Outer.v, "lib")
    eq(__LOC__, Enclosing_name_alias.Made.Near.l, "loc")
    eq(__LOC__, Enclosing_name_alias.Made.made, Enclosing_name_modtype_lib.T(7))
    eq(__LOC__, Enclosing_name_alias.Held.Held.v, "lib")
    eq(__LOC__, Enclosing_name_alias.Pair.w, Enclosing_name_modtype_lib.W.Q(2))
  })
  test("an exception of an enclosing module", () => {
    let caught = try throw(Enclosing_name_alias.Z.Y.Deep.Again(4)) catch {
    | Enclosing_name_lib.Failed(n) => n
    }
    eq(__LOC__, caught, 4)
  })
  test("the module type of a nested module", () => {
    eq(__LOC__, Enclosing_name_typeof.M.X.Near.l, "own")
    eq(__LOC__, Enclosing_name_typeof.M.X.Y.Near.l, "own")
  })
})
