// Values used only for their effect: what of them stays as a statement, and
// which variables a dropped value still uses.
@val external use: 'a => unit = "use"
@val external h: int => unit = "h"
@val external on: (int => int) => unit = "on"
@val external bool: unit => bool = "bool"
@val external num: unit => int = "num"
external lor: (int, int) => int = "%orint"
type v = A(int) | B(int) | C(int)
type r = {x: int, y: int}

// A pure value after an effect is one statement with it.
let pureAfterAnEffect = (a, n, o: r, q) => {
  ignore({
    use(1)
    lor(a, a)
  })
  while bool() {
    use(1)
    ignore([n])
  }
  if bool() {
    h(1)
    ignore(o.x)
  } else {
    h(2)
    ignore(!q)
  }
  use(3)
}

// A variable, a constant and a function are no value at all here.
let noValueAfterAnEffect = (a, g: int => int) => {
  ignore({
    h(1)
    a
  })
  ignore({
    h(2)
    "text"
  })
  ignore({
    h(3)
    x => g(x + a)
  })
  {
    let l = [a]
    h(4)
    ignore(l)
  }
  use((
    {
      ignore({
        h(5)
        a
      })
      num()
    },
    a,
  ))
}

// The branches of an unused conditional are read for their value first.
let unusedBranches = (q, g, k: int => int) => {
  while {
    if bool() {
      h(1)
    }
    !bool()
  } {
    h(2)
  }
  if q {
    h(3)
  } else {
    let _x = bool() ? g : k
  }
  if q {
    on(g)
    let _b = bool() ? g : k
  } else if bool() {
    ignore(bool() ? x => x + 1 : x => x + 2)
  }
  if q {
    if !bool() {
      let _b = bool()
    } else if bool() {
      ()
    } else {
      ()
    }
  }
}

// A test with nothing to choose still uses its variable.
let testOfNothing = v =>
  switch v {
  | A(_) => {
      let f = bool()
      if {
        h(1)
        f
      } {
        ()
      } else {
        ()
      }
    }
  | B(_) => use(1)
  | C(_) => {
      let f = bool()
      if {
        h(2)
        f
      } {
        ()
      }
      use(2)
    }
  }
let sequencesInATest = (f, k: int => int) => {
  if {
    on(f)
    let _b = bool() ? f : k
    bool()
  } {
    use(1)
  } else {
    use(2)
  }
  if {
    let w = bool()
    ignore([w])
    w
  } {
    use(3)
  }
}

// A conditional or a call of which nothing stays is no statement, so what is
// around it is still one comma.
@val external two: ('a, 'b) => int = "two"
let nothingInAComma = (a, q) => {
  use({
    use(1)
    ignore(q ? 1 : 2)
    num()
  })
  use(bool() ? {
      use(2)
      ignore(q ? 1 : 2)
      ignore(h(3))
    } : ())
  while {
    h(4)
    ignore(q ? 1 : a)
    bool()
  } {
    use(5)
  }
  two(num(), {
    ignore(q ? 1 : a)
    a
  })
}

// An unused `switch` stays, also when its cases are empty.
let emptySwitches = (s, n) => {
  ignore(
    switch s {
    | "a" => 1
    | "b" => 2
    | "c" => 3
    | _ => 4
    },
  )
  use(1)
  ignore(
    switch n {
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | _ => 4
    },
  )
}

// What a `Some` holds, and a call of raw code, as the body of an arrow.
let arrows = () => {
  use(() => Some(A(num())))
  use(() => %raw("f")(1))
}

// An object is in parentheses where it is a statement.
let unusedObjects = (g: unit => int) => {
  let a = A(num())
  h(1)
  ignore(a)
  let b = B(g())
  ignore(b)
  let c = #tag(num())
  h(2)
  ignore(c)
  h(3)
}

// The member of a local module is a value like any other; that of another
// module is none.
module type Members = {
  let v: int
  module N: {
    let w: int
  }
}
module LocalMembers = (X: Members) => {
  let argument = two(
    {
      use(1)
      ignore({
        use(2)
        X.v
      })
      num()
    },
    3,
  )
  let sequence = () => {
    ignore({
      h(1)
      X.v
    })
    h(2)
  }
  let branches = c => {
    if c {
      ignore({
        h(1)
        X.N.w
      })
    } else {
      ignore(num())
    }
    h(2)
  }
  let clauses = c => {
    switch c {
    | 0 =>
      h(1)
      ignore(X.v)
    | 1 => h(2)
    | 2 => ignore(num())
    | _ =>
      ignore({
        h(3)
        X.N.w
      })
    }
    h(4)
  }
  let loops = () => {
    for _ in 0 to 3 {
      h(1)
      ignore(X.v)
    }
    while bool() {
      ignore({
        h(2)
        X.v
      })
    }
  }
}
let unpacked = (m: module(Members)) => {
  module M = unpack(m)
  ignore({
    h(1)
    M.v
  })
  h(2)
}
module Bound = {
  let v = num()
  let f = () => 1
}
let boundInAFunction = c => {
  module B = {
    let v = num()
    let f = () => Bound.v
  }
  if c {
    h(1)
    ignore(B.v)
  }
  ignore({
    h(2)
    Bound.v
  })
  h(3)
  B.f
}
let ofAnotherModule = c => {
  if c {
    h(1)
    ignore(Math.abs)
  }
  ignore({
    h(2)
    Math.Constants.pi
  })
  h(3)
}

// The block of a guard is opened after a value, so its last `throw` ends the
// branch.
exception First
exception Second
let guardInABranch = (p, q) => {
  if p {
    use(1)
    if q {
      throw(First)
    } else {
      use(2)
      throw(Second)
    }
  } else {
    use(3)
  }
  use(4)
}

// A pure value before an unused pure conditional at the end of a body.
let pureAtTheEnd = (a, c) =>
  while bool() {
    use(1)
    ignore(a + c)
    ignore(a > c ? a : c)
  }

// A pure value and the empty block of a pure conditional leave neither a value
// nor a statement, so an effect before them stays in the comma.
let effectStaysAValue = (a, c) => {
  if {
    ignore({
      ignore({
        use(1)
        -a
      })
      ignore(-c)
      a > c ? a : c
    })
    bool()
  } {
    use(2)
  }
  use({
    let _ = {
      ignore([num()])
      ignore({"k": a})
      a > c ? a : c
    }
    ignore(c)
    [a]
  })
}

// So do two empty blocks, and a variable after a pure value.
let emptyBlocksOpenEachOther = (a, c, q) => {
  use({
    ignore({
      ignore(num())
      ignore(q ? a : c)
      a > c ? a : c
    })
    num()
  })
  use({
    ignore({
      ignore(num())
      ignore({
        ignore(-a)
        q ? a : c
      })
      a
    })
    num()
  })
}

// One empty block alone is a statement, also before a variable, and makes one
// of the effect before it.
let effectIsAStatement = (a, c, q) => {
  use({
    ignore({
      use(1)
      a > c ? a : c
    })
    num()
  })
  use({
    ignore({
      ignore(num())
      ignore(q ? a : c)
      a
    })
    num()
  })
  if {
    ignore({
      ignore({
        ignore(-a)
        num()
      })
      q ? a : c
    })
    bool()
  } {
    use(2)
  }
}

// A switch of which nothing is left is an empty block as well.
type kind = Line(int) | Box(int, int) | Point | Empty
let nothing = (a, c, kind) =>
  switch kind {
  | Line(_) => a
  | Box(_, _) => c
  | Point => a
  | Empty => -c
  }
let emptySwitchBlocks = (a: int, c: int, q, kind) => {
  use({
    ignore({
      ignore(num())
      switch kind {
      | Line(_) => a
      | Box(_, _) => c
      | Point => a
      | Empty => -c
      }
    })
    num()
  })
  use({
    ignore({
      ignore(num())
      ignore(-a)
      switch kind {
      | Line(_) => a
      | Box(_, _) => c
      | Point => a
      | Empty => -c
      }
    })
    num()
  })
  use({
    ignore({
      ignore(num())
      ignore(q ? a : c)
      switch kind {
      | Line(_) => a
      | Box(_, _) => c
      | Point => a
      | Empty => -c
      }
    })
    num()
  })
  use({
    ignore({
      ignore(num())
      ignore({
        ignore(-a)
        switch kind {
        | Line(_) => a
        | Box(_, _) => c
        | Point => a
        | Empty => -c
        }
      })
      c
    })
    num()
  })
}
