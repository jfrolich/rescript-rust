// `N.M1` is itself an alias, of `M1`.
let x = {
  module A1 = Units.N.M1
  module A2 = A1
  module A3 = A2
  A3.v2
}
let _: unit = x
