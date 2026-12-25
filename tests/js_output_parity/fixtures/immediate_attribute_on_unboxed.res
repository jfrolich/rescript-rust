type e = A | B
@unboxed type inner = Inner(e)
@immediate @unboxed type outer = {inner: inner}
@immediate type alias = outer
module M: {
  @immediate type t
  let make: int => t
} = {
  @unboxed type n = N(int)
  @unboxed type t = {n: n}
  let make = x => {n: N(x)}
}
let eq = (a: outer, b: outer) => a == b
let less = (a: alias, b: alias) => a < b
let abstract = (a: M.t, b: M.t) => a == b
