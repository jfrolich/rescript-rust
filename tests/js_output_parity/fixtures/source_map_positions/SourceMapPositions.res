// The map is compared with OCaml's. One form per place that gives a
// position to a node, or none.
module type S = {
  let x: int
  exception E(int)
}

// `await` and `...` stand at the position of their operand, which keeps it.
let awaited = async g => {
  let x = await g(1)
  x + (await g(2))
}
let moduleRead = async () => {
  module M = await Stdlib_List
  M.length(list{1})
}
let moduleValue = async () => {
  module M = await Stdlib_List
  M.length
}
@variadic @val external many: array<int> => unit = "many"
let spreadArgument = (a, b) => many([a, ...b])
type word = {start: float, text: string, alignedStart?: float}
let word = (start, text): word => {start, text}
let spreadObject: array<word> = [{...word(1000., "a"), alignedStart: 1.}]

// A path has no position.
module F = (X: S) => {
  let y = X.x
  let g = f => f(X.x)
  let e = X.E(1)
}

// The field of an or-pattern is read at the pattern.
type t = A(int, int) | B(int, int)
let second = x =>
  switch x {
  | A(_, s) | B(_, s) => s
  }
let both = x =>
  switch x {
  | A(q, s) | B(q, s) => s + q
  }
let tagged = x =>
  switch x {
  | #A(a, b) | #B(a, b) => a + b
  }

// A pattern under an unboxed constructor is matched like any other.
type payload = {value: int}
@unboxed type wrapped = Wrapped(payload)
@unboxed type pair = Pair((int, int))
let unwrap = x =>
  switch x {
  | Wrapped({value}) => value * 2
  }
let first = x =>
  switch x {
  | Pair((a, _)) => a * 2
  }

// A `let` that can fail throws at its pattern.
let refutable = x => {
  let B(n, _) = x
  n
}

// A function printed as the function it calls keeps its position.
let equal = (x, y) => x == y
let compare = Pervasives.compare
let callback = f => f((x, y) => compare(x, y))
@val external load: string => string = "require"
let kind = () => typeof(load)
