// A text that has the name of a constructor with a payload is no value of it, but can be one
// of another case.
module Text = {
  @unboxed type t = Obj({y: int}) | Text(string)
  let coerce = (x: [#Obj]) => (x :> t)

  let show = x =>
    switch x {
    | Obj({y}) => "obj " ++ Int.toString(y)
    | Text(s) => "text " ++ s
    }
}

// `unknown` takes every value.
module Any = {
  type any = unknown
  @unboxed type t = | @as("1") One | @as("A") Any(any)
  let coerce = (x: [#1 | #A]) => (x :> t)

  let show = x =>
    switch x {
    | One => "one"
    | Any(_) => "any"
    }
}

module Constant = {
  type t = A | B(int)
  let coerce = (x: [#A]) => (x :> t)

  let show = x =>
    switch x {
    | A => "none"
    | B(n) => "b " ++ Int.toString(n + 1)
    }
}

module Alias = {
  type text = string
  @unboxed type t = | @as("A") Text(text)
  let coerce = (x: [#A]) => (x :> t)

  let show = x =>
    switch x {
    | Text(s) => "text " ++ s
    }
}

let results = [
  Text.show(Text.coerce(#Obj)),
  Any.show(Any.coerce(#1)),
  Any.show(Any.coerce(#A)),
  Constant.show(Constant.coerce(#A)),
  Alias.show(Alias.coerce(#A)),
]
