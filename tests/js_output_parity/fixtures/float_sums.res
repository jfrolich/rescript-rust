// Integer literals in a sum of floats. A sum that overflows is not here: OCaml
// writes another number.
external f: int => float = "%identity"
@val external g: unit => float = "g"
let both = () => (Int.toFloat(1) +. Int.toFloat(2), Int.toFloat(1) -. Int.toFloat(2))
let twice = x => x +. Int.toFloat(1) +. Int.toFloat(2)
let through = x => x +. f(1) +. f(2)
let negative = x => (x +. Int.toFloat(-1), x -. Int.toFloat(-1))
let mixed = x => (x +. f(1) -. f(2), x -. f(1) +. f(2), x +. f(1) +. f(-2))
let effects = () => g() +. f(1) +. f(2)
let first = x => f(1) +. x +. f(2)
let literals = x => x +. 1. +. 2.
let ints = x => x + 1 + 2
let edges = x => (x +. f(-2147483647), x -. f(-2147483647), x -. f(-2147483648))
let intEdges = x => (x + -2147483647, x - -2147483647)
