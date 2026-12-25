open Mocha
open Test_utils

// `Many(_)` is its array at runtime, but it is not the only constructor of its
// type, so its argument can be a value of the same recursive group.
@unboxed type rec t = Text(string) | Many(array<t>)

let rec items = [Text("a")]
and all = Many(items)

describe(__MODULE__, () => {
  test("an unboxed constructor over a value of the group", () => {
    switch all {
    | Many([Text(text)]) => eq(__LOC__, text, "a")
    | _ => ok(__LOC__, false)
    }
  })
})
