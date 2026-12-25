// A tuple that is matched where it is written is not built, also with a case
// for an exception.

open Mocha
open Test_utils

exception Stop(int)

let get = x => x < 0 ? throw(Stop(x)) : x

let components = (x, y) =>
  switch (get(x), get(y)) {
  | (0, _) => "zero"
  | (a, b) if a == b => "same"
  | (a, b) => `${Int.toString(a)} ${Int.toString(b)}`
  | exception Stop(n) => `stop ${Int.toString(n)}`
  }

let whole = x =>
  switch (get(x), "t") {
  | (1, _) => (0, "one")
  | pair => pair
  | exception Stop(n) => (n, "stop")
  }

let unread = x =>
  switch (get(x), x) {
  | _ => "done"
  | exception _ => "stop"
  }

let nested = (x, y) =>
  switch ((get(x), y), get(y)) {
  | ((1, _), _) => 1
  | ((a, 2), b) | ((_, a), b) => a * 10 + b
  | exception Stop(_) => -1
  }

describe(__MODULE__, () => {
  test("a case binds the components", () => {
    eq(__LOC__, [components(0, 1), components(2, 2), components(1, 2)], ["zero", "same", "1 2"])
    eq(__LOC__, [components(-1, -2), components(1, -2)], ["stop -1", "stop -2"])
  })
  test("a case binds the tuple", () => {
    eq(__LOC__, [whole(1), whole(2), whole(-3)], [(0, "one"), (2, "t"), (-3, "stop")])
  })
  test("no case reads the tuple", () => {
    eq(__LOC__, [unread(1), unread(-1)], ["done", "stop"])
  })
  test("a tuple in the tuple", () => {
    eq(__LOC__, [nested(1, 5), nested(3, 2), nested(3, 4), nested(-1, 0)], [1, 32, 44, -1])
  })
})
