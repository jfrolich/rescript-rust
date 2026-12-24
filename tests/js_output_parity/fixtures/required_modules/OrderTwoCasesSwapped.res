// The second case comes before the first.
@val external log: 'a => unit = "console.log"
type t = Leaf(int) | Node(int, int)
let f = x =>
  switch x {
  | Leaf(n) =>
    let _ = import(Effects.other)
    n
  | Node(a, b) =>
    let _ = Effects.k
    a + b
  }
