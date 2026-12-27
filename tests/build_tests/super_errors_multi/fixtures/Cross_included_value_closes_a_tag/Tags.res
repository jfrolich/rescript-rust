module M = {
  type t = {x: int}
  external first: [< #A(t) | #C] => unit = "first"
  external second: [< #A(t) | #C] => unit = "second"

  let both = x => {
    first(x)
    second(x)
  }
}

include M
