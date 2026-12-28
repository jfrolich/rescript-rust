type needsA<'x> constraint 'x = [> #A]
type both<'x> constraint 'x = [> #A | #B]

type held<'b> = {of_: option<both<'b>>, value: 'b} constraint 'b = [< #A | #B]
type wrapped<'b> = Wrapped(option<both<'b>>, 'b) constraint 'b = [< #A | #B]
type maybe<'b> = {of_: option<needsA<'b>>, value: 'b} constraint 'b = [< #A | #B]

type target = | @as("B") Second | @as("A") First

let name = target =>
  switch target {
  | First => "First"
  | Second => "Second"
  }

let make = (): held<_> => {of_: None, value: #A}
let wrap = (): wrapped<_> => Wrapped(None, #B)
