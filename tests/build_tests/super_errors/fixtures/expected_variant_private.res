// A private abbreviation does not say which type `One` is of.
module M: {
  type t = private One | Two
  type v = private t
} = {
  type t = One | Two
  type v = t
}

open M
type other = One | Other

let f = (y: M.v) =>
  switch y {
  | One => 0
  | _ => 1
  }
