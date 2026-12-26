open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a package over a block's name for an outer module type", () => {
    module M = unpack(Local_module_type_alias.returned("a"))
    eq(__LOC__, M.v, "a")
  })

  test("the same for another unit's module type, below an array and a ref", () => {
    let sum = Local_module_type_alias.passed(
      3,
      all =>
        all->Array.reduce(
          0,
          (sum, x) => {
            module M = unpack(x: Unpack_in_functor_modtypes.Abstract with type t = string)
            sum + M.v
          },
        ),
    )
    eq(__LOC__, sum, 6)
  })

  test("a package over the block's own module type stays in the block", () => {
    eq(__LOC__, Local_module_type_alias.inside(7), (7, Some(7)))
  })
})
