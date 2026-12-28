// The constraint of `needs` makes `#A` required, but the row does not hold it as present.
type needs<'x> constraint 'x = [> #A]
type held<'b> = {of_: option<needs<'b>>, value: 'b} constraint 'b = [< #A]

let f = (x: held<_>) => (x.value :> string)
