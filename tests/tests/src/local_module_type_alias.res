// A module type bound in a block may name one from outside it: a package over
// that name leaves the block as a package over the outer module type.
module type S = {
  type t
  let v: t
}

let returned = (type a, v: a) => {
  module L = {
    module type T = S
    module type U = T
  }
  module M = {
    type t = a
    let v = v
  }
  module(M: L.U with type t = a)
}

// The outer module type is another unit's.
let passed = (
  type a,
  v,
  k: array<module(Unpack_in_functor_modtypes.Abstract with type t = a)> => int,
) => {
  module L = {
    module type T = Unpack_in_functor_modtypes.Abstract
  }
  module M = {
    type t = a
    let v = v
  }
  let made = module(M: L.T with type t = a)
  let all = ref([])
  all := [made, made]
  k(all.contents)
}

// One over the block's own module type is used inside the block.
let inside = (type a, v: a) => {
  module L = {
    module type S = {
      let v: a
    }
  }
  let make = () => {
    module M = {
      let v = v
    }
    module(M: L.S)
  }
  let get = (x: module(L.S)): a => {
    module M = unpack(x)
    M.v
  }
  let kept = ref(None)
  kept := Some(make())
  (get(make()), kept.contents->Option.map(get))
}
