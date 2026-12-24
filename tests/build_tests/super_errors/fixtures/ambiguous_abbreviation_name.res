// A type variable against an abbreviation it occurs in, which an equation makes
// equal to `int`: the error names the abbreviation.
type rec k<_> = K: k<int> | S: k<string>

let f = (type a, w: k<a>) => {
  module M = {
    type p<'x> = a
  }
  switch w {
  | K =>
    let g = (z: 'v, h: M.p<'v>) => [z, h]
    ignore(g)
  | _ => ()
  }
}
