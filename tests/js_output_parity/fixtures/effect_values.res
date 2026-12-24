// Values that only run for their effect, and what stays of them.
@module("m") external imported: int = "imported"
@val external f: 'a => int = "f"
@val external g: 'a => unit = "g"
@val external c: bool = "c"

type pair = (int, int)
type r = {a: int, b: int}
type copied = {x: int, y: int, z?: int}
@val external base: copied = "base"

module Parentheses = {
  let record = n => {
    let p = {a: f(n), b: 1}
    ignore(p)
    1
  }
  let option = n => {
    let p = Some({a: f(n), b: 1})
    ignore(p)
    1
  }
}

module PureOperands = {
  let after = (n, w) => {
    let l = (f(0), n + n)
    w
  }
  let before = (n, w) => {
    let l = (n + n, f(0))
    w
  }
  let object = (n, w) => {
    let l = (f(0), {"u": n, "w": 1}, f(2))
    w
  }
  let field = (w: r) => {
    let l = (f(0), w.a, f(2))
    w
  }
  let functions = n => {
    if c {
      g(1)
      g(2)
    } else {
      let l = (f(1), true, "a", 2.5, () => n)
      g(2)
    }
    g(4)
  }
  let otherModule = n => {
    let l = (f(1), Math.Constants.pi, n + 1)
    g(2)
  }
  let inTry = n => {
    let x = try {
      g(1)
      ignore((n, true, () => n))
      n
    } catch {
    | _ => 1
    }
    3
  }
}

module Conditionals = {
  let samePureBranches = (n, w) => {
    let q = (f(7) > 1 ? w : w, n + 1)
    n
  }
  let calls = n => {
    let q = (f(7) > 1 ? f(1) : f(2), n + 1)
    n
  }
  let oneCall = (n, w) => {
    let q = (f(7) > 1 ? f(1) : w, n + 1, f(8), n > 2)
    n
  }
  let lastInBranch = n =>
    if n > 1 {
      let l = {a: f(1), b: n + 1}
    }
  let constantTest = () => {
    let p = (#c :> [#a(int, pair) | #b(int) | #c])
    switch p {
    | #a(x, (_, y)) => x + y
    | #b(x) => x
    | #c => 0
    }
  }
}

module UnusedImport = {
  let only = () => {
    let p = (imported, 1)
    1
  }
}

module Projections = {
  type v = A(int, pair) | I({x: pair, y: int}) | C(pair) | D
  let known = n => {
    let p = I({x: (f(n), n), y: n})
    g(p)
    switch p {
    | A(a, _) => a
    | I({x: (_, a), y}) => a + y
    | C((a, _)) => a
    | D => 0
    }
  }
}

let _ = {...base, x: f(1)}
let _ = {
  ...base,
  x: {
    g(3)
    f(1)
  },
}
