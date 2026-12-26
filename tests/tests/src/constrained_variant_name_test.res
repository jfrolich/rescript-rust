open Mocha
open Test_utils

// The name of a variant through the alias `L` is renamed with the signature.
module type S = module type of Constrained_variant_name_alias
module Q: S = Constrained_variant_name_alias

describe("Constrained_variant_name", () => {
  test("a constrained variant through a copied signature", () => {
    eq(__LOC__, Q.value, #b)
  })
})
