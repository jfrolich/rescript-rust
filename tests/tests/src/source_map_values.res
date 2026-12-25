// The values of a record that have a position in the source map: a function
// that is written as the one it calls, and a value of another module. A
// variable has none.
@module("node:path") external separator: string = "default"

type operations = {compare: (int, int) => int, size: list<int> => int, name: string}

let name = Math.random() > 2. ? "a" : "b"

let sizes = operations => operations.size(list{1, 2}) + operations.compare(1, 2)

let written = () =>
  sizes({
    compare: (a, b) => compare(a, b),
    size: list => List.length(list),
    name,
  })

let imported = () =>
  sizes({
    compare: (a, b) => a + b,
    size: List.length,
    name: separator,
  })

// A spread has the position of its operand before the dots and behind them.
@variadic @val external max: array<int> => int = "Math.max"
let spreadArgument = (first, others) => max([first, ...List.toArray(others)])

type word = {start: float, text: string, end?: float}
let word = (start, text) => {start, text}
let spreadObject = text => {...word(1., text), end: 2.}

// The only argument of a call that is a function has none, also of a `Some`.
external any: 'a => 'b = "%identity"
let someFunction = value => Some(any(() => value))
