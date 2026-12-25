type t = One
let a = One
module M = {
  type t = Two
  let b: t = a
}
