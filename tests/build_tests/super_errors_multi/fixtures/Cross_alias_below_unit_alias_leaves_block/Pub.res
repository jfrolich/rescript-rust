module A = Lib
let v = {
  module Q = A
  Q.J.v
}
