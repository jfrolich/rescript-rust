module A = Lib.Top.I
let v = {
  module Q = A
  Q.v
}
let _: unit = v
