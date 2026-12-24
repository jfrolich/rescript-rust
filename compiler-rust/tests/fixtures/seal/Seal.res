// Every decision of the seal a source reaches, but for JSX (docs/THREE_TREES.md,
// "T6e: the print forms"). Seal.ocaml.js is what the OCaml compiler writes of
// it: bsc -nopervasives -w -a Seal.res
external g: unit => unit = "g"
external num: unit => int = "num"
external bool: unit => bool = "bool"
external use: 'a => unit = "use"
external not: bool => bool = "%boolnot"
external \"&&": (bool, bool) => bool = "%sequand"
external \"||": (bool, bool) => bool = "%sequor"
external lor: (int, int) => int = "%orint"
external seq: (int, int) => bool = "%equal"
external ignore: 'a => unit = "%ignore"
external remove: 'a => unit = "delete"
type box = {mutable content: int, name?: string}
type rec shape = Dot | Circle(int) | Square({size: int, inner: shape})

// A function at the top, one that returns the unit value, one that only calls.
let run = () => {
  g()
  g()
}
let twice = (x, y) => {
  use(x)
  use(y)
  num()
}
let alias = (x, y) => twice(x, y)
let swapped = (x, y) => twice(y, x)
let apply = f => f(1)
@directive("'use x'")
let directed = (x, y) => twice(x, y)
let nothing = () => ()
let object = () => {"a": num()}
let pair = () => (num(), num())
let curried = x => {
  g()
  y => twice(x, y)
}

// Values nobody reads, and one that is `undefined`.
let dead = () => {
  let _pure = 1
  let _effect = num()
  let absent = None
  use(absent)
  use(absent)
  num()
}

// `if` in every shape, at the end of a function and before it.
let branches = (a, b) => {
  if a {
    g()
  } else if b {
    use(b)
    g()
  } else {
    use(a)
  }
  if a {
    ()
  } else {
    g()
  }
  if a {
    g()
  } else {
    if b {
      g()
    }
    use(b)
  }
  if a {
    use(a)
  }
}
let last = (a, b) =>
  if a {
    g()
    if b {
      g()
      g()
    }
  }

// Loops.
let loops = (n, box) => {
  while bool() {
    g()
  }
  while true {
    if bool() {
      box.content = num()
    }
  }
  for i in 0 to n {
    use(i)
  }
  for i in num() downto num() {
    use(() => i)
    g()
  }
}

// Chains and sequences.
let chains = (a, b, c) => {
  use(a && (b && c))
  use(a || (b || c))
  use(a && (b || c))
  use((a && b) || c)
  use(not(a && b))
  use(lor(num(), lor(num(), num())))
  use({
    g()
    {
      g()
      num()
    }
  })
}

let measure = shape => {
  switch shape {
  | Dot => g()
  | Circle(size) =>
    use(size)
    g()
  | Square({size, inner}) =>
    use(size)
    use(inner)
  }
  switch shape {
  | Dot => 0
  | Circle(size) => size
  | Square({size}) if seq(size, 3) => {
      let local = () => {
        use(size)
        g()
      }
      local()
      local()
      size
    }
  | Square(_) => num()
  }
}

let guarded = () =>
  try {
    g()
    num()
  } catch {
  | _ => 0
  }

module Inner = {
  let value = num()
  let method = () => {
    g()
    use(value)
  }
}

let make = (~name=?, content) => {content, ?name}
let empty = make(1)
let drop = box => remove(box)

use(run)
use((x, y) => twice(x, y))
use(() => ())
if bool() {
  let local = () => {
    g()
    g()
  }
  use(local)
  use(local)
}
let globals = window => {
  use(window)
  %raw(`window`)
}

// Chains of `&` and `^`, a function that is a statement, a callee that is
// assigned, and a zero a splice brings.
external land: (int, int) => int = "%andint"
external lxor: (int, int) => int = "%xorint"
external subf: (float, float) => float = "%subfloat"
let ands = (x, y, z) => land(x, land(y, z))
let xors = (x, y, z) => lxor(x, lxor(lxor(y, z), x))
let dropped = () => {
  ignore((num(), (x: int) => x))
  g()
}
let two = (x: int, y: int) => {
  use(x)
  use(y)
  num()
}
let top = try {
  g()
  two
} catch {
| _ => two
}
let call = (x: int, y: int) => top(x, y)
let negated = x => {
  let sb = (z, x) => {
    while bool() {
      g()
      use(x)
    }
    g()
    subf(z, x)
  }
  use(1)
  sb(0., x)
}
