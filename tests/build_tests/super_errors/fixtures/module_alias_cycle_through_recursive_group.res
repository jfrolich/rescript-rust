// Two modules that hold aliases of each other: following X must end.
module rec A: {
  module I = B
} = {
  module I = B
}
and B: {
  module I = A
} = {
  module I = A
}

module X = A.I.I
module Y = X
let z = Y.v
