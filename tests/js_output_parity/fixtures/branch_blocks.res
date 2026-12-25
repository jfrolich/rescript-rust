// A branch that is one block is opened before the rules of `if` look at it:
// they see the last statement of the branch, and a nested `if` in a block
// stays a statement of its own.
exception E(int)
@val external log: 'a => unit = "log"
@val external num: unit => int = "num"
@val external test: int => bool = "test"
type point = {mutable k: int}

let throwInBothBranches = (b, g) =>
  1 + if b != 1 {
    if b != 2 {
      if g() {
        throw(E(1))
      } else {
        throw(E(3))
      }
    } else {
      throw(E(2))
    }
  } else {
    0
  }

let throwInNestedBranches = (c, d, e, g) =>
  1 +
  if c {
    if d {
      if e {
        g()
        throw(E(1))
      } else {
        throw(E(2))
      }
    } else {
      throw(E(3))
    }
  } else {
    g()
    4
  }

let assignedToAField = (r, c, d) => {
  r.k = if c {
    if d {
      throw(E(1))
    } else {
      throw(E(2))
    }
  } else {
    log(1)
    3
  }
  r
}

let sameBranches = (n, c) =>
  switch c {
  | 'a' if n < 1 => log("s")
  | 'x' | 'y' =>
    log(2)
    ()
  | 'a' if n < 1 =>
    if test(1) {
      throw(E(2))
    } else {
      throw(E(1))
    }
  | _ => log(3)
  }

@unboxed type small = @as(3n) A | @as(null) B | Text(string)
type poly = [#c0 | #c1 | #P0(int) | #P1(int)]

let inALoop = (x: poly, y: unit => small) =>
  for i in 0 to 2 {
    switch x {
    | #P1(_) =>
      switch y() {
      | B => continue
      | Text(_) => throw(E(1))
      | _ => throw(E(1))
      }
    | _ => log(i)
    }
  }

let twoThrowingCases = (x: unit => poly, y) =>
  for _ in 0 to 2 {
    switch x() {
    | #c0 =>
      switch y {
      | Text(_) => throw(E(1))
      | _ => throw(E(2))
      }
    | #c1 => continue
    | _ =>
      switch y {
      | Text(_) => throw(E(3))
      | _ => throw(E(4))
      }
    }
  }

// The result of a conditional value and of `&&` is declared before the
// statements of the test, that of `||` after them.
let declaredBeforeTheTest = (g, r) => {
  let x = switch g(1) {
  | 1 =>
    let y = g(2)
    y > 1 ? 1 : 2
  | _ => 3
  }
  r.k = if (
    try g(3) catch {
    | _ => 1
    }
  ) > 1 {
    try g(1) catch {
    | E(n) => n
    | _ => 2
    }
  } else {
    x
  }
  r
}

let conjunction = (g, h) =>
  h(
    try g(1) catch {
    | _ => false
    } &&
    try g(2) catch {
    | _ => true
    },
  )

let disjunction = (g, h) =>
  h(
    try g(1) catch {
    | _ => false
    } ||
    try g(2) catch {
    | _ => true
    },
  )

let conjunctionForItsEffect = (g: int => bool) => {
  ignore(
    try g(1) catch {
    | _ => false
    } &&
    try g(2) catch {
    | _ => true
    },
  )
  log(1)
}

let nestedTests = (g, h) =>
  h(
    if (
      if (
        try g(1) catch {
        | _ => false
        }
      ) {
        try g(2) catch {
        | _ => true
        }
      } else {
        false
      }
    ) {
      try g(3) catch {
      | _ => true
      }
    } else {
      true
    },
  )

// The value of an assignment and of a loop is unit: a call of one unit
// argument has none.
let assignment = f => {
  let x = ref(0)
  let y = f({x := 1})
  let z = f({
    while test(x.contents) {
      x := x.contents + 1
    }
  })
  let u = f({
    for i in 0 to 3 {
      log(i)
    }
  })
  (x.contents + y, z, u)
}

// Nothing behind a `throw` is read.
let valueBehindAThrow = (r, n) => {
  r.k = switch throw(E(1)) {
  | 0 =>
    log(1)
    3
  | 1 =>
    log(2)
    4
  | m => m
  }
  r.k + n
}

let argumentBehindAThrow = (n, g) =>
  g(
    switch throw(E(1)) {
    | 0 =>
      log(1)
      3
    | m => m
    },
    n,
  )

// A `switch` whose cases do nothing keeps an empty line.
let nothingToDo = (st, s, t) =>
  switch (t, s) {
  | ((_, true), _) => st := 2
  | (_, "a" | "b") => ()
  | ((1, true), _) => st := 2
  | ((1 | 2, _), "") => ()
  | _ => ()
  }

// A dispatch after a `let` is opened too, in every continuation.
let dispatchAfterALet = (x: poly, y: unit => small) => {
  switch x {
  | #P1(_) =>
    switch y() {
    | B => throw(E(2))
    | _ => throw(E(1))
    }
  | _ => log(1)
  }
  log(2)
}

let throwingMatchWithAnExceptionCase = g => {
  let n = switch (g(3): list<int>) {
  | list{0 | 1, 1, 0} | list{..._} | list{2, ..._} => throw(E(1))
  | exception E(n) => n
  }
  log(n)
}

// The default of a variant that has cases without and with a payload is
// compiled for each of the two, with its `let`.
type shape = Nothing | Unknown | Circle(int) | Square(int) | Label(int)

let defaultOfTwoSides = (shapes: array<shape>) =>
  switch shapes {
  | [Label(_)] => ()
  | [_, s] | [s] => {
      let q = 2
      if q == 1 {
        ()
      } else {
        log(s)
      }
    }
  | _ => ()
  }

// The default action stands in a clause and, behind a guard, in the default.
// No `else` stays where its declarations are split into fields or dropped:
// nothing is declared twice then.
@unboxed type untagged = N(int) | T(string) | B(bool) | D(Date.t) | A(array<int>)
type pair = {k: int, j: int}

let splitInTwoClauses = x => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(Not_found)
  | _ => {
      let p = {k: num(), j: num()}
      log(p.k)
      p.j
    }
  }
  r + 1
}

let droppedInTwoClauses = (x, n) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(Not_found)
  | _ => {
      let p = {k: num(), j: n}
      log(1)
      ignore(p)
      5
    }
  }
  r + 1
}

let functionDroppedInTwoClauses = x => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(Not_found)
  | _ => {
      let g = z => {
        log(z)
        z
      }
      ignore(g)
      5
    }
  }
  r + 1
}

let ignoredInTwoClauses = x => {
  ignore(
    switch x {
    | T(_) => 1
    | D(_) => throw(Not_found)
    | _ => {
        let p = num()
        log(1)
        p
      }
    },
  )
  9
}

let moduleInTwoClauses = (x, n) => {
  ignore(
    switch x {
    | T(_) => 1
    | D(_) => throw(Not_found)
    | _ => {
        module M = {
          let a = n
          let b = num()
        }
        log(M.a)
        M.b
      }
    },
  )
  9
}
