// gadt_below_tag_existential.res below an exception, in a `try`.
type rec e = E('b, 'b => int): e
exception R([#A | #B(e)])
let f = g =>
  try g() catch {
  | R(#B(E(v, h))) => (v, h)
  }
