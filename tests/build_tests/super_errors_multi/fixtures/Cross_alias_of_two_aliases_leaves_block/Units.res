module M1 = {
  type t2 = D | E
  let v2 = D
}
module N = {
  module M1 = M1
}
