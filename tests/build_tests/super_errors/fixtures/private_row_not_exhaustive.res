// A private open row can have tags its type does not name, so a match that
// names all it does name is not exhaustive: through a functor's parameter, a
// module's signature and an alias, with payloads and nested in other patterns.
module type S = {
  type t = private [> #A | #B(int)]
  let v: t
}
module F = (S: S) => {
  let f = (p: S.t) =>
    switch p {
    | #A => 1
    | #B(_) => 2
    }
}
module M: S = {
  type t = [#A | #B(int) | #C]
  let v = #C
}
type alias = M.t
let alias = (p: alias) =>
  switch (p, 1) {
  | (#A, _) => 1
  | (#B(_), _) => 2
  }
let nested = (p: option<M.t>) =>
  switch p {
  | Some(#A | #B(_)) => 1
  | None => 2
  }
let (#A | #B(_): M.t) = M.v
let parameter = (#A | #B(_): M.t) => 1

// Exhaustive: a last case for the other tags, and a private closed row.
let other = (p: M.t) =>
  switch p {
  | #A => 1
  | #B(_) => 2
  | _ => 3
  }
module Closed: {
  type t = private [< #A | #B]
  let v: t
} = {
  type t = [#A]
  let v = #A
}
let closed = switch Closed.v {
| #A => 1
| #B => 2
}
