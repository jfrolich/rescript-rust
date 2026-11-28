// Closed polymorphic variants whose fields are present as they stand coerce
// to string or int; the target may be an abbreviation of the primitive.

type s = string

let toString = (x: [#a | #b]) => (x :> string)

let toInt = (x: [#1 | #2]) => (x :> int)

let toAbbreviation = (x: [#a | #b]) => (x :> s)

// The same rows coerce to a declared variant, also when the row of x is
// the closed row a unification linked it to.

type t = | @as("a") A | @as("b") B

let toVariant = (x: [#a | #b]) => (x :> t)

let linkedToClosed = x => {
  let g = (_: [#a | #b]) => ()
  g(x)
  let _ = [x, #a]
  (x :> t)
}

let closedAfterOpen = x => {
  let _ = [x, #a]
  let g = (_: [#a | #b]) => ()
  g(x)
  (x :> t)
}
