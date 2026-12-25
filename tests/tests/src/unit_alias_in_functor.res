// `In` is another unit, reached through the result of a functor. Its types
// are those of that unit, not items of `Al.In`.
module Sub = {
  module F = (P: {}) => {
    module In = Unit_alias_target
  }
  module Al = F({})
  module M = Al.In
  module Again = M
  let v = 1
}

module Deep2 = {
  module Deep1 = {
    module Sub = Sub
    module F = (P: {}) => {
      module Q = {
        module In = Unit_alias_target
      }
    }
    module Al = F({})
    module M = Al.Q.In
  }
  module M = Deep1.M
}

module type Of_sub = module type of Sub
module Here: Of_sub = Sub
let here: Here.M.t = Unit_alias_target.Named("here")
