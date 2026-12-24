// A value of another module is read again where a switch needs it twice, as a
// variable is.
@val external g: 'a => unit = "g"
let value = () =>
  switch Shapes.shape {
  | Empty => 0
  | Unknown => 1
  | Circle(r) => r
  | Square({side}) => side
  }
let effect = () =>
  switch Shapes.other {
  | Empty => g(1)
  | Unknown => g(2)
  | Circle(r) => g(r)
  | Square(_) => ()
  }
let untagged = () =>
  switch Shapes.untagged {
  | Null => "null"
  | Text(s) => s
  | Number(_) => "number"
  }
let nested = switch Shapes.Nested.shape {
| Empty => 0
| Square({side}) => side
| _ => 2
}
