open Mocha
open Test_utils

module I = Include_alias_of_named_type
module E = Include_alias_of_named_type_elsewhere

describe("Include_alias_of_named_type", () => {
  test("a module read through an included alias", () => {
    eq(__LOC__, I.Name.Sub.v, 2)
    eq(__LOC__, I.Open.y, 2)
    eq(__LOC__, I.Include.v, 2)
    eq(__LOC__, I.Argument.R.w, 4)
    eq(__LOC__, I.TypeOf.Again.v, 2)
    eq(__LOC__, I.Pack.Again.v, 2)
    eq(__LOC__, I.Unpack.Sub.v, 2)
    eq(__LOC__, I.Applied.Sub.v, 2)
    eq(__LOC__, I.Signature.Sub.v, 2)
    eq(__LOC__, I.Sub.v, 2)
  })
  test("a module read through an included alias of another file", () => {
    eq(__LOC__, E.NameNamed.Sub.v, 2)
    eq(__LOC__, E.OpenNamed.y, 2)
    eq(__LOC__, E.IncludeNamed.v, 2)
    eq(__LOC__, E.ArgumentNamed.R.w, 4)
    eq(__LOC__, E.TypeOfNamed.Again.v, 2)
    eq(__LOC__, E.PackNamed.Again.v, 2)
    eq(__LOC__, E.NameInline.Sub.v, 2)
    eq(__LOC__, E.OpenInline.y, 2)
    eq(__LOC__, E.IncludeInline.v, 2)
    eq(__LOC__, E.ArgumentInline.R.w, 4)
    eq(__LOC__, E.TypeOfInline.Again.v, 2)
    eq(__LOC__, E.PackInline.Again.v, 2)
    eq(__LOC__, E.NamePlain.Sub.v, 2)
    eq(__LOC__, E.OpenPlain.y, 2)
    eq(__LOC__, E.IncludePlain.v, 2)
    eq(__LOC__, E.ArgumentPlain.R.w, 4)
    eq(__LOC__, E.TypeOfPlain.Again.v, 2)
    eq(__LOC__, E.PackPlain.Again.v, 2)
    eq(__LOC__, E.Unpack.Sub.v, 2)
    eq(__LOC__, E.Applied.Sub.v, 2)
    eq(__LOC__, E.Signature.Sub.v, 2)
  })
})
