// Where `K` is gone, its type is named where the last alias leads.
let x = {
  module M3 = Units.M1
  module K = M3
  K.v2
}
let _: unit = x
