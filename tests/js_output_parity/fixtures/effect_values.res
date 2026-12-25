// Values that only run for their effect, and what stays of them.
@module("m") external imported: int = "imported"
@val external f: 'a => int = "f"
@val external g: 'a => unit = "g"
@val external c: bool = "c"

type pair = (int, int)
type r = {a: int, b: int}
type copied = {x: int, y: int, z?: int}
@val external base: copied = "base"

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

// A record of 20 or more fields, some optional: a field that is not written is
// not the element at its position among the written ones.
module Wide = {
  type wide = {
    k: int,
    a1?: int, a2?: int, a3?: int, a4?: int, a5?: int, a6?: int, a7?: int,
    a8?: int, a9?: int, a10?: int, a11?: int, a12?: int, a13?: int, a14?: int,
    a15?: int, a16?: int, a17?: int, a18?: int, a19?: int,
    l: int,
  }
  let constant = () => {
    let p = {k: 1, a3: 33, l: 2}
    g(p)
    (p.a1, p.a2, p.a3, p.l)
  }
  let variables = (n, m) => {
    let p = {k: n, a3: m, l: 2}
    g(p)
    (p.a1, p.a2, p.a3, p.l)
  }
  let tested = (n, m, o) => {
    let p = {k: n, a5: ?o, a6: n, l: m}
    g(p)
    switch p.a1 {
    | Some(x) => x
    | None => p.l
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

// A function body in which a declaration was dropped keeps its braces.
module Dropped = {
  let glo = (1, f(0))
  let value = n => (w: int) => {
    let p = (glo, w)
    ignore((imported, p))
    n
  }
  let unit = n => (w: int) => {
    let p = () => n + w
    ignore((imported, p))
  }
  let spliced = n => (w: int) => {
    let k = x => {
      let j = z => {
        ignore(f(z))
        z + w
      }
      j(x + 1)
    }
    k(n)
  }
}

// A toplevel binding that only dropped code names does not count as a use.
type cell = {mutable u: int, w: pair}
let _ = {
  let t = (1, f(1))
  let l = {u: 1, w: t}
  ignore(l.w)
}
let _ = {
  let t = (2, f(2))
  let rec k = () => {
    ignore(k())
    t
  }
  1
}
let _ = {
  let t = (3, f(3))
  let k = () => t
  let _ = (k, k)
  1
}
include (
  {
    let t = (4, f(4))
    let rec unused = n => n > 3 ? t : unused(n + 1)
    and used = n => n > 3 ? n : used(n + 1)
  }: {
    let used: int => int
  }
)

// What stays: a function that is reached only through an alias, a recursive
// group or an assignment, or by a binding whose value has an effect.
include (
  {
    let aliased = n => f(n) + f(n + 1)
    let alias = aliased
    let rec even = n => n == 0 ? g(1) : odd(n - 1)
    and odd = n => n == 0 ? helper(n) : even(n - 1)
    and helper = n => g(f(n))
    let assigned = n => f(n) * f(n + 2)
    let cell = ref(n => n + 1)
    if c {
      cell := assigned
    }
    let forEffect = n => f(n) - f(n + 3)
    let unusedResult = g(forEffect)
    let shown = [alias, cell.contents]
    let start = n => even(n + 1)
  }: {
    let shown: array<int => int>
    let start: int => unit
  }
)

// An external of a module that is never used still imports the module, as does
// one in a module that is dropped; a function of a module does not.
%%private(@module("./private") external value: int = "w")
%%private(@module("./privateDefault") external default: int = "default")
%%private(@module("./privateCall") external call: int => int = "h")
module Empty: {} = {
  @module("./dropped") external value: int = "w"
  let unused = () => value
}
let inFunction = () => {
  module Local = {
    @module("./local") external value: int = "w"
    let unused = value
  }
  1
}

// A declaration that nothing reads becomes its value without the `undefined`
// of the assignment, unless the last read goes with a later pass.
type written = {mutable field: int}
let unreadAssignment = (r: written) => {
  let x = r.field = 1
  let rec y = n => {
    ignore(x)
    y(n)
  }
  2
}
let unreadAssignmentLater = (r: written) => {
  let x = r.field = 1
  let y = {"a": () => x}
  ignore(y)
  2
}

// A recursive value that is no function keeps what it reads.
let read = f(1)
type rec ring = {v: int, next: unit => ring}
%%private(let rec ring = {v: read, next: () => ring})

// An optional field that a literal of a large record leaves out, read from the
// literal, through a function, and from a variable that an array read gives.
module Unwritten = {
  type wide = {
    w0: int, w1?: int, w2?: int, w3?: int, w4?: int, w5?: int, w6?: int, w7?: int,
    w8?: int, w9?: int, w10?: int, w11?: int, w12?: int, w13?: int, w14?: int,
    w15?: int, w16?: int, w17?: int, w18: string, w19: pair, w20: int,
  }
  type part = {x: int, y?: int}
  let literal = n => ({w0: n, w3: 4, w18: "a", w19: (1, 2), w20: 9}: wide).w5
  let written = n => ({w0: n, w3: 4, w18: "a", w19: (1, 2), w20: 9}: wide).w3
  let effect = n => ({w0: f(n), w18: "a", w19: (1, 2), w20: 9}: wide).w5
  let both = r => (r.w1, r.w2, r.w3)
  let inlined = n => both({w0: n, w3: 4, w18: "a", w19: (1, 2), w20: 9})
  let field = n => {x: n, y: ?({w0: n, w18: "a", w19: (1, 2), w20: 9}: wide).w5}
  let element = n => {
    let r = Array.getUnsafe(
      [
        ({w0: n, w18: "a", w19: (1, n), w20: 3}: wide),
        {w0: read, w18: "b", w19: (n, 2), w20: 4},
      ],
      1,
    )
    g(r.w5)
    g(r.w20)
  }
}

// A pure expression that ends the program is a use of what it reads.
type whole = {first: int, second: int}
type part = {second: int}
let whole: whole = {first: f(1), second: 3}
let {first: _, ...part as part} = whole
g(part)
ignore(whole.first)
