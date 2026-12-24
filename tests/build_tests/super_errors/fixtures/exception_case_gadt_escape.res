// The existential of `E` must not leave the exception case that opens it.
type rec e = E('b): e
exception X(e)
let f = g =>
  switch g() {
  | exception X(E(v)) => Some(v)
  | _ => None
  }
