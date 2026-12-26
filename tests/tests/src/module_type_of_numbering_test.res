open Mocha
open Test_utils

module Again: module type of Module_type_of_numbering_copy = Module_type_of_numbering_copy
module M: Again.T5 = {
  module R = Module_type_of_numbering.Oth
}

let all: M.R.Bl.In.a = [M.R.Bl.In.v, Black]

describe("Module_type_of_numbering", () => {
  test("the types of a module type keep apart in another file", () => {
    eq(__LOC__, all->Array.length, 2)
  })
})
