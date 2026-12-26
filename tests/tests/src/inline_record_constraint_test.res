// A parameter that a constraint gives a type is no parameter of the type of the
// inline record.
type t<'a> = A({x: 'a}) constraint 'a = int

let v = A({x: 1})
let read = (v: t<int>) =>
  switch v {
  | A({x}) => x
  }

type two<'a, 'b> = First({x: 'b}) | Second({y: 'a}) constraint 'a = array<'b>

let first = First({x: 1})
let both = [first, Second({y: [1]})]
