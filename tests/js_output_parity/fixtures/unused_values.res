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
