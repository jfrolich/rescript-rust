// The existential of `E` must not leave its case, also below a tag.
type rec e = E('b, 'b => int): e
let f = x =>
  switch x {
  | #A(E(v, h)) => (v, h)
  }
