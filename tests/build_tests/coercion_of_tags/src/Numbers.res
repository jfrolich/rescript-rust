// `#1` is a number at run time, `#"01"` a string.
type int_ = int
type padded = | @as("01") One | @as("02") Two

let number = (x: [#1 | #2]) => (x :> int_)
let string = (x: [#"01" | #"02"]) => (x :> padded)

// A number coerces to a variant whose switch tests it apart from strings.
module Int_ = {
  @unboxed type t = Text(string) | Num(int)
  let coerce = (x: [#1 | #2]) => (x :> t)

  let show = x =>
    switch x {
    | Text(s) => "text " ++ s
    | Num(n) => "num " ++ Int.toString(n + 1)
    }
}

module Float_ = {
  @unboxed type t = Text(string) | Num(float)
  let coerce = (x: [#1 | #a]) => (x :> t)

  let show = x =>
    switch x {
    | Text(s) => "text " ++ s
    | Num(n) => "num " ++ Float.toString(n +. 1.)
    }
}

module Literal = {
  @unboxed type t = | @as(1) One | Text(string)
  let coerce = (x: [#1 | #"1.5"]) => (x :> t)

  let show = x =>
    switch x {
    | One => "one"
    | Text(s) => "text " ++ s
    }
}

module Both = {
  @unboxed type t = Text(string) | @as("1") One | Num(int)
  let coerce = (x: [#1 | #2]) => (x :> t)

  let show = x =>
    switch x {
    | One => "one"
    | Text(s) => "text " ++ s
    | Num(n) => "num " ++ Int.toString(n + 1)
    }
}

let results = [
  Int.toString(number(#2) + 1),
  switch string(#"02") {
  | One => "One"
  | Two => "Two"
  },
  Int_.show(Int_.coerce(#1)),
  Float_.show(Float_.coerce(#1)),
  Float_.show(Float_.coerce(#a)),
  Literal.show(Literal.coerce(#1)),
  Literal.show(Literal.coerce(#"1.5")),
  Both.show(Both.coerce(#1)),
]
