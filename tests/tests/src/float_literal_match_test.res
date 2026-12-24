open Mocha
open Test_utils

// The literals of a column are compared by their value, not by their text.
let separators = x =>
  switch x {
  | 1_000. => 1
  | 2_000. => 2
  | _ => 3
  }

let hexadecimal = x =>
  switch x {
  | 0x1p3 => 1
  | 0x1p4 => 2
  | 0x1.8p1 => 3
  | _ => 4
  }

let pair = (x, y) =>
  switch (x, y) {
  | (1e3, 1) => 1
  | (1_000., 2) => 2
  | (0x1.f4p9, 3) => 3
  | (2_000., _) => 4
  | _ => 5
  }

describe(__MODULE__, () => {
  test("separators", () => {
    eq(__LOC__, [1000., 2000., 0.]->Array.map(separators), [1, 2, 3])
  })

  test("hexadecimal", () => {
    eq(__LOC__, [8., 16., 3., 0.]->Array.map(hexadecimal), [1, 2, 3, 4])
  })

  test("one value in three spellings", () => {
    eq(__LOC__, [1, 2, 3, 4]->Array.map(y => pair(1000., y)), [1, 2, 3, 5])
    eq(__LOC__, pair(2000., 1), 4)
  })
})
