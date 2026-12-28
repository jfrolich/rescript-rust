// Where `K` can be named, its type is named through it.
let f = () => {
  module M3 = Units.M1
  module K = M3
  let _: unit = K.v2
}
