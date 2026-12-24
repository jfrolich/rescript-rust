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
