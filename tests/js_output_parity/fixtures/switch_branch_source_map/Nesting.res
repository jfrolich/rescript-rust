// The comma expression of a branch has the nesting of its source, so two
// branches with the same calls are one only when they are nested alike.
@val external a: int => unit = "a"
@val external b: int => unit = "b"
@val external v: int => int = "v"
@val external c: unit => bool = "c"

type u = P | Q
type t = A | B | C
type r = {mutable m: int, mutable n: int}

let nestedApart = x => {
  switch x {
  | P =>
    {
      a(1)
      b(2)
    }

    a(3)
  | Q =>
    a(1)
    b(2)
    a(3)
  }
  a(9)
}

let nestedAlike = x => {
  switch x {
  | P =>
    {
      a(1)
      b(2)
    }

    a(3)
  | Q =>
    {
      a(1)
      b(2)
    }

    a(3)
  }
  a(9)
}

let two = () => {
  a(1)
  b(2)
}

let twoAndThree = x => {
  switch x {
  | P =>
    two()
    b(3)
  | Q =>
    a(1)
    b(2)
    b(3)
  }
  a(9)
}

let plainIfApart = x => {
  if x {
    {
      a(1)
      b(2)
    }

    a(3)
  } else {
    a(1)
    b(2)
    a(3)
  }
  a(9)
}

// A conditional with two pure arms is a statement, not a value.
let pureArms = x => {
  switch x {
  | "p" =>
    a(1)
    ignore(c() ? 1 : 2)
  | _ =>
    a(1)
    ignore(c() ? 1 : 2)
  }
  a(9)
}

let pureArmsPlainIf = x => {
  if x {
    a(1)
    ignore(c() ? 1 : 2)
  } else {
    a(1)
    ignore(c() ? 1 : 2)
  }
  a(9)
}

let onlyPureArms = x => {
  if x {
    ignore(c() ? 1 : 2)
  } else {
    ignore(c() ? 1 : 2)
  }
  a(9)
}

// The leading expressions are one statement before a store, a return, a loop
// or a throw too, in a catch handler and in an ordinary clause.
let handler = x => {
  let k = switch x {
  | A => v(1)
  | _ =>
    {
      b(2)
      a(4)
    }

    v(5)
  }
  v(k) + v(k)
}

let clauses = n => {
  let k = switch n {
  | 1 =>
    a(1)
    b(1)
    v(1)
  | 2 =>
    a(2)
    v(2)
  | 3 => v(3)
  | _ =>
    {
      a(4)
      b(4)
    }

    v(4)
  }
  v(k) + v(k)
}

let returned = n =>
  switch n {
  | 1 =>
    a(1)
    b(1)
    v(1)
  | 2 => v(2)
  | 3 =>
    a(3)
    v(3)
  | _ =>
    a(4)
    b(4)
    v(4)
  }

let beforeStatements = n => {
  switch n {
  | 1 =>
    a(1)
    b(1)
    while c() {
      a(2)
    }
  | 2 =>
    a(2)
    b(2)
    throw(Not_found)
  | 3 =>
    a(3)
    b(3)
    let q = v(3)
    a(q + q)
  | _ => a(4)
  }
  a(9)
}

// A store in the middle of a sequence keeps its position.
let storeInHead = r => {
  if c() {
    {
      a(1)
      r.n = 1
    }

    a(2)
  }
  a(9)
}

let stores = r => {
  if c() {
    {
      a(1)
      r.n = 1
    }

    {
      r.m = 2
      a(3)
    }
  } else {
    b(1)
  }
  a(9)
}

let localStore = x => {
  let z = ref(0)
  switch x {
  | "a" =>
    a(1)
    z := 2
  | _ =>
    a(1)
    z := 2
  }
  a(z.contents)
}

// A branch that is a guard and what follows it: the guard has the position.
let guards = (x, n) => {
  switch x {
  | A =>
    switch n {
    | "a" => throw(Not_found)
    | _ => a(2)
    }
  | B => a(3)
  | C =>
    b(1)
    a(2)
  }
  a(9)
}

// The same in a value position.
let guardedValue = x => {
  let k = switch x {
  | "a" =>
    switch x {
    | "i" => throw(Not_found)
    | _ =>
      a(1)
      two()
      5
    }
  | "b" => 2
  | _ => 3
  }
  a(k + k)
}

// The same in the handler of a static catch.
let guardedHandler = (x, n, s) => {
  switch (x, n) {
  | (A, 1) => a(1)
  | (B, _) | (_, 3) =>
    switch s {
    | "i" => throw(Not_found)
    | _ => a(7)
    }
  | _ => a(8)
  }
  a(9)
}

// The branches of an `else if` are compared as lists of statements, so a call
// after a statement is not joined to what follows it.
let elseIf = (x, r) => {
  if x {
    ignore(c() ? 1 : 2)

    {
      b(1)
      r.n = 1
    }
  } else if c() {
    {
      ignore(c() ? 1 : 2)
      b(1)
    }

    r.n = 1
  } else {
    b(7)
  }
  a(9)
}

let elseIfLocalStore = (x, r) => {
  let z = ref(0)
  if x {
    b(2)

    {
      z := v(3)
      r.n = 1
      r.m = v(1)
    }
  } else if c() {
    {
      {
        b(2)
        z := v(3)
      }

      r.n = 1
    }

    r.m = v(1)
  } else {
    b(7)
  }
  a(z.contents)
}
