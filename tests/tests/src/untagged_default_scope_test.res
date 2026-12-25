// The default action of an unboxed variant is printed in two clauses of one
// `switch`. OCaml declares its `match` twice in that scope, so the module did
// not load.
open Mocha
open Test_utils

@unboxed type value = N(int) | T(string) | B(bool) | D(Date.t) | A(array<int>)

exception IsDate

let classify = (x, y: unit => value) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ =>
    switch y() {
    | T(_) => 3
    | N(_) => 4
    | _ => 5
    }
  }
  r + 1
}

// A variable that is assigned and one that a function captures.
let count = (x, n) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let total = ref(n)
      let add = by => total := total.contents + by
      add(1)
      add(2)
      total.contents
    }
  }
  r + 1
}

// A function that calls itself.
let sum = (x, n) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let rec down = n => n <= 0 ? 0 : n + down(n - 1)
      down(n) + down(1)
    }
  }
  r + 1
}

let seen = ref(0)

// A function called once, in tail position. Put in the place of its call in
// both clauses, its parameter would be declared twice.
let once = (x, y: unit => int): int =>
  switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let add = z => {
        for i in 0 to z {
          seen := seen.contents + i
        }
        z
      }
      add(y())
    }
  }

// The same with a function that calls itself.
let countdown = (x): int =>
  switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let rec down = z => z < 1 ? 0 : down(z - 1)
      down(3)
    }
  }

// The default holds the action a third time, for a date.
let deeper = (x, y: unit => int): int =>
  switch x {
  | T(_) => 1
  | A(_) => 4
  | _ => {
      let total = ref(y())
      total := total.contents + 2
      let add = () => total := total.contents + 1
      add()
      add()
      total.contents
    }
  }

// The same with a variable that only a function reads.
let captured = (x, n): int =>
  switch x {
  | T(_) => 1
  | A(_) => 4
  | _ => {
      let own = ref(n)
      let add = () => {
        own := own.contents + 1
        seen := seen.contents + own.contents
      }
      add()
      add()
      n
    }
  }

describe(__MODULE__, () => {
  test("the default action stands in two clauses", () => {
    eq(__LOC__, 2, classify(T("a"), () => N(1)))
    eq(__LOC__, 4, classify(N(1), () => T("a")))
    eq(__LOC__, 5, classify(B(true), () => N(1)))
    eq(__LOC__, 6, classify(A([]), () => A([])))
    eq(
      __LOC__,
      "date",
      switch classify(D(Date.make()), () => N(1)) {
      | _ => "none"
      | exception IsDate => "date"
      },
    )
  })
  test("its variables are assigned, captured and recursive", () => {
    eq(__LOC__, (2, 14, 14), (count(T("a"), 10), count(N(1), 10), count(A([]), 10)))
    eq(__LOC__, (2, 8, 8), (sum(T("a"), 3), sum(N(1), 3), sum(A([]), 3)))
  })
  test("its function is called once", () => {
    eq(__LOC__, (1, 3, 3), (once(T("a"), () => 3), once(N(1), () => 3), once(A([]), () => 3)))
    eq(__LOC__, 12, seen.contents)
    eq(__LOC__, (1, 0, 0), (countdown(T("a")), countdown(N(1)), countdown(A([]))))
  })
  test("the default holds the action once more", () => {
    let at = x => deeper(x, () => 5)
    eq(__LOC__, (1, 4, 9, 9, 9), (at(T("a")), at(A([])), at(N(1)), at(B(true)), at(D(Date.make()))))
  })
  test("a variable that only a function reads", () => {
    seen := 0
    eq(__LOC__, (1, 5, 5), (captured(T("a"), 5), captured(N(1), 5), captured(D(Date.make()), 5)))
    eq(__LOC__, 26, seen.contents)
  })
})
