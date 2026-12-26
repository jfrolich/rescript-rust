open Mocha
open Test_utils

module Again = {
  include Private_row_group.M
  let same: array<Private_row_group.M.t> = [w.x]
}

let number = (t: Private_row_group.M.t) =>
  switch t {
  | #B(n) => n
  | _ => 0
  }

let wide = (Again.w.x :> [> #A | #B(int)])

let inner = switch Again.w.y {
| #C(t) => number(t)
| _ => -1
}

describe(__MODULE__, () => {
  test("private rows of a recursive group of another unit", () => {
    eq(__LOC__, number(Again.w.x), 2)
    eq(__LOC__, wide, #B(2))
    eq(__LOC__, inner, 0)
    eq(__LOC__, Array.length(Again.same), 1)
  })
  test("a private row of an argument without a name, in another unit", () => {
    eq(__LOC__, Private_row_group.Nested.Direct.get()->Obj.magic, "b")
    let named = Private_row_group.named()
    eq(__LOC__, named->Obj.magic->JSON.stringifyAny, Some(`{"NAME":"a","VAL":4}`))
  })
})
