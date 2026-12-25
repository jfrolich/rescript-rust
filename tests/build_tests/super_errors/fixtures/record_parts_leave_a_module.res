// Both parts of the pair are one type: what leaves the module gives both the name
// they have outside.
type point = {x: int}
external pass: ('a, 'a => int) => int = "pass"

let f = (keep, first) => {
  module M = {
    type t = point = {x: int}
  }
  pass(first ? ({M.x: 0}, {M.x: 0}) : ({M.x: 0}, {M.x: 0}), ((a, b)) => {
    ignore(keep(a))
    (b: string)
  })
}
