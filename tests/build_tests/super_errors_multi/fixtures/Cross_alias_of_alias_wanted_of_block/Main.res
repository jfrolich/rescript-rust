// The type of a block is compared where the modules of the block are gone.
let _: unit = {
  module M3 = Units.M1
  module K = M3
  K.v2
}
