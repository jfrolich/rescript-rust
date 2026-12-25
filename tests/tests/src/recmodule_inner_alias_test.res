open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a field of the second module", () => eq(__LOC__, Recmodule_inner_alias.direct, 2))
  test("its module included", () => eq(__LOC__, Recmodule_inner_alias.included, 2))
})
