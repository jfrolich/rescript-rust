// Forms whose positions in the source map the printer places by itself.
@@warning("-8")

@val external read: unit => 'a = "read"

type name = Anonymous | Named(string)

// The `switch` on the string and the value it reads both have a position.
let onString = () =>
  switch read() {
  | Named("a") =>
    switch read() {
    | Anonymous => 1
    }
  | Named("b") => 1
  }

type rec shape = Dot(string, int) | Group(shape) | Leaf(int)
type item = Item({m: int, n: shape})

// The statements of the inner `switch` stand among those of the case, and the
// first has its position.
let inCase = (n, x) =>
  switch x {
  | 2 => n
  | 0 as p =>
    switch Item({m: 7, n: Leaf(read())}) {
    | Item({m: 2 as q, n: Group(Dot(_, 0))}) | Item({n: Dot(_, q)}) => p + q
    | Item({n: _}) => n
    }
  | _ => 2
  }
