// The module a constraint names is read through an alias, so it counts as an
// alias itself and the constrained module holds a copy of it.
module Lib = {
  module Other = {
    module In = {
      type t = K(int)
      let k = K(1)
      let show = (K(n)) => n
    }
    module type Holder = {
      let v: string
      module In = In
      module Al = In
    }
    module Al: Holder = {
      let v = "Lib.Other.Al"
      module In = In
      module Al = In
    }
  }
}

module type Outer = {
  module In = Lib
}
module Unpacked = unpack(module({module In = Lib}: Outer))

module Apply = (P: {module In = Lib}) => {
  module In = P.In
}
module Applied = Apply({
  module In = Lib
})

module Named = Lib

module type T1 = {
  module Q: module type of Unpacked.In.Other.Al
  let v: string
}
module Z1: T1 with module Q = Unpacked.In.Other.Al = {
  module Q = Unpacked.In.Other.Al
  let v = "z1"
}

module type T2 = {
  module Q: module type of Applied.In.Other.Al
}
module Z2: T2 with module Q = Applied.In.Other.Al = {
  module Q = Applied.In.Other.Al
}

module type T3 = {
  module Q: module type of Named.Other.Al
}
module Z3: T3 with module Q = Named.Other.Al = {
  module Q = Named.Other.Al
}
module Z4: T3 with module Q := Named.Other.Al = {}

// Not through an alias: the module itself.
module Z5: T3 with module Q = Lib.Other.Al = {
  module Q = Lib.Other.Al
}
