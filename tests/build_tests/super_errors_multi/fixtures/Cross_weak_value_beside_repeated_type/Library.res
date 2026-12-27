type cell<'a> = {mutable contents: 'a}
external cell: 'a => cell<'a> = "%makeref"
type held<'a> = Nothing | Held('a)
type label = Label

module Source = {
  // The hidden row of `row` is no item of a module that is an alias.
  type row = private {.."k": int}
  type t = A
  let weak = cell(Nothing)
}
module Copy = Source
type repeated = Copy.t = A
let () = Source.weak.contents = Held(Label)
