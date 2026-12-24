// `%unsafe_eq` of two options compares what is in them; `===` keeps the
// wrapping. The answer is the same: the runtime has one object for each depth.
external eq: ('a, 'a) => bool = "%unsafe_eq"

let values = (x, y) => Some(x) === Some(y)
let notEqual = (x, y) => Some(x) !== Some(y)

let guard = (x, y) =>
  switch (Some(x), Some(y)) {
  | (a, b) if a === b => 1
  | _ => 2
  }

let nested = (x, y) => eq(Some(Some(x)), Some(Some(y)))
let strings = "a" === "b"
let nones = None == None
