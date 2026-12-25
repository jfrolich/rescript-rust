open Mocha
open Test_utils
open Exception_module_named_as_unit

describe(__MODULE__, () => {
  test("the unit", () => eq(__LOC__, ofUnit(Exception_unit_target.Boom("3")), "unit 3"))
  test("a local module", () => eq(__LOC__, ofLocal, ["local 1", "other"]))
  test("an argument of a functor", () =>
    eq(
      __LOC__,
      [
        ReadArgument.read(Argument.Sub.Boom("4")),
        ReadArgument.read(Exception_unit_target.Boom("5")),
      ],
      ["argument 4", "other"],
    )
  )
})
