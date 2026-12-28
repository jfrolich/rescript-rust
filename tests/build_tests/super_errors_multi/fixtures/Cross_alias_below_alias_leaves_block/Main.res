// `R.M1` is an alias of `Units.M1`, for `R` is one of `Units`.
module R = Units
let x = {
  module K = R.M1
  K.v2
}
let _: unit = x
