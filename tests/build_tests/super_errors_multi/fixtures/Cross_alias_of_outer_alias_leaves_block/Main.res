// `M3` can still be named, but the last alias leads to `Units.M1`.
module M3 = Units.M1
let x = {
  module K = M3
  K.v2
}
let _: unit = x
