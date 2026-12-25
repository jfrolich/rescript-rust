// Accepted, `shout` would call `toUpperCase` on a number.
module M: {
  type t<'p> = 'a constraint 'p = ('a, 'b)
  let to: 'x => t<('x, 'y)>
  let un: t<('x, 'y)> => 'y
} = {
  type t<'p> = 'a constraint 'p = ('b, 'a)
  external to: 'x => t<('x, 'y)> = "%identity"
  let un = x => x
}
let s: string = M.un((M.to(1): M.t<(int, string)>))
let shout = s->String.toUpperCase
