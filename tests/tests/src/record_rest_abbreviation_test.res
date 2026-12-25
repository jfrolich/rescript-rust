open Mocha
open Test_utils

// The fields of the rest have the types of the record itself, whatever
// abbreviation the matched value has.
type pair<'a, 'b> = {left: 'a, right: 'b}
type named<'b> = pair<string, 'b>
type renamed<'b> = named<'b>
type swapped<'b, 'a> = pair<'a, 'b>
type id<'a> = 'a
type right<'b> = {right: 'b}

let twice = ({left, ...right<int> as rest}: renamed<int>) => (left, rest.right + 1)
let swap = ({left, ...right<int> as rest}: swapped<int, string>) => (left, rest.right + 1)
let through = ({left, ...right<int> as rest}: id<named<int>>) => (left, rest.right + 1)

describe(__MODULE__, () => {
  test("the rest of an abbreviated record", () => {
    eq(__LOC__, twice({left: "a", right: 1}), ("a", 2))
    eq(__LOC__, swap({left: "b", right: 2}), ("b", 3))
    eq(__LOC__, through({left: "c", right: 3}), ("c", 4))
  })
})
