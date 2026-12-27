open Mocha
open Test_utils

// Neither value is weak: the parameter occurs nowhere in the type.
let one = Variant_drops_parameter_source.make(2)
let two = Variant_drops_parameter_source.pair(2)

let asInt: Variant_drops_parameter_source.tag<int> = one
let asString: Variant_drops_parameter_source.tag<string> = one

describe(__MODULE__, () => {
  test("a value of a variant that drops its parameter is polymorphic", () => {
    eq(__LOC__, (asInt :> [#T(int)]), (asString :> [#T(int)]))
    eq(__LOC__, two, (#T(0), 2))
  })
})
