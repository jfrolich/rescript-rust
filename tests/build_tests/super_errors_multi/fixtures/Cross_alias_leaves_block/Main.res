// Where `K` is gone, its type is named where the alias leads.
let x = {
  module K = Units.M1
  K.v2
}
let _: unit = x
