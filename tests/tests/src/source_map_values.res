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
