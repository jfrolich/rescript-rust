// Closed polymorphic variants whose fields are present as they stand coerce
// to string or int; the target may be an abbreviation of the primitive.

type s = string

let toString = (x: [#a | #b]) => (x :> string)

let toInt = (x: [#1 | #2]) => (x :> int)

let toAbbreviation = (x: [#a | #b]) => (x :> s)
