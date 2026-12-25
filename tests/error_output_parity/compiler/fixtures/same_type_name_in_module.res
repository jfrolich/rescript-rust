// error-output-parity: Typecore.Expr_type_clash, two types of one name, told apart by their numbers
type t = One
let a = One
module M = {
  type t = Two
  let b: t = a
}
