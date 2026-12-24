// A conditional in return position returns one value only when neither branch
// needs statements. `ignore(c() ? 1 : 2)` is the statement `c();`, not a value.
@val external a: int => unit = "a"
@val external b: int => unit = "b"
@val external v: int => int = "v"
@val external c: unit => bool = "c"

type q = X | Y | Z

let pureArms = x =>
  if x {
    ignore(c() ? 1 : 2)
  } else {
    ignore(c() ? 1 : 2)
  }

let elseIf = x =>
  if x {
    a(1)
    ignore(c() ? 1 : 2)
  } else if c() {
    a(1)
    ignore(c() ? 1 : 2)
  } else {
    b(7)
  }

let value = x =>
  if x {
    ignore(c() ? 1 : 2)
    v(3)
  } else {
    ignore(c() ? 1 : 2)
    v(3)
  }

// Equal calls, nested alike and apart.
let alike = x =>
  if x {
    a(1)
    b(2)
    a(3)
  } else {
    a(1)
    b(2)
    a(3)
  }

let apart = x =>
  if x {
    {
      a(1)
      b(2)
    }

    a(3)
  } else {
    a(1)

    {
      b(2)
      a(3)
    }
  }

let shortCircuit = (x, y) =>
  if x {
    a(1)
    y && c()
  } else {
    a(1)
    y || c()
  }

let rec loop = (x, n) =>
  if n > 5 {
    loop(x, n - 1)
  } else if x {
    a(1)
    ignore(c() ? 1 : 2)
  } else {
    a(1)
    ignore(c() ? 1 : 2)
  }

let rec loopApart = (x, n) =>
  if n > 5 {
    loopApart(x, n - 1)
  } else if x {
    {
      a(1)
      b(2)
    }

    a(3)
  } else {
    a(1)

    {
      b(2)
      a(3)
    }
  }

let clauses = (e, x) =>
  switch e {
  | X =>
    if x {
      ignore(c() ? 1 : 2)
    } else {
      ignore(c() ? 1 : 2)
    }
  | Y => a(2)
  | Z => a(3)
  }

// Without effects the statement is an empty block, and still a statement.
let pureTest = (x, y) =>
  if x {
    {
      a(1)
      ignore(y ? 1 : 2)
    }

    b(2)
  } else {
    {
      a(1)
      ignore(y ? 1 : 2)
    }

    b(2)
  }

let pureTestEffect = (x, y) => {
  if x {
    {
      a(1)
      ignore(y ? 1 : 2)
    }

    b(2)
  } else {
    {
      a(1)
      ignore(y ? 1 : 2)
    }

    b(2)
  }
  a(9)
}

// A discarded variable, function or member of a module after a call has no
// output at all.
let discarded = n =>
  if c() {
    ignore({
      b(2)
      n
    })
  } else {
    a(1)
  }

let discardedFunction = n =>
  if c() {
    ignore({
      b(2)
      x => x + n
    })
  } else {
    a(1)
  }

let discardedMember = () =>
  if c() {
    ignore({
      b(2)
      List.length
    })
  } else {
    a(1)
  }

// A sequence that ends in one has none either.
let discardedNested = n =>
  if c() {
    {
      b(2)

      {
        ignore(() => ignore(c() ? 1 : 2))
      }
    }

    a(3)
  } else {
    b(2)

    {
      ignore(n)
    }
    a(3)
  }

let rec discardedInLoop = (x, n) =>
  if n > 5 {
    discardedInLoop(x, n - 1)
  } else if x {
    switch n {
    | 1 | 2 => a(2)
    | 3 =>
      ignore({
        b(2)
        n
      })
    | _ => a(1)
    }
  } else {
    b(2)
  }

// A member of a local module is a property read, which stays.
module type Value = {
  let v: int
}
module LocalMember = (X: Value) => {
  let returned = () =>
    if c() {
      ignore({
        b(2)
        X.v
      })
    } else {
      a(1)
    }
}

// A conditional whose branches are pure is a statement also when it prints
// nothing, and then the branches of the outer one are not values.
let emptyThenStatement = (y, n) =>
  if c() {
    {
      ignore(y ? 1 : 2)
    }
    {
      ignore(c() ? 1 : 2)
    }
    n
  } else {
    {
      ignore(y ? 1 : 2)
    }
    {
      ignore(c() ? 1 : 2)
    }
    3
  }
let statementThenEmpty = (y, n) =>
  if c() {
    {
      ignore(c() ? 1 : 2)
    }
    {
      ignore(y ? 1 : 2)
    }
    n
  } else {
    {
      ignore(c() ? 1 : 2)
    }
    {
      ignore(y ? 1 : 2)
    }
    3
  }
let emptyAtTheEnd = (y, n) =>
  if c() {
    ignore(y ? 1 : 2)
  } else {
    ignore(y ? 1 : 2)
    a(n)
  }

// The test of a discarded conditional is a call of the runtime.
let discardedTest = (test, u, v, x, y) =>
  if test {
    ignore(u > v ? x : y)
  } else {
    a(3)
    a(4)
  }
