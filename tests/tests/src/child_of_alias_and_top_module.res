// Read by `child_of_alias_and_top_module_test`. `Far.Mid` is an alias of
// `Held.Sub`; the last `In` of this file is another module than its `In`.
module Held = {
  module Sub = {
    type t = K(string)
    let k = K("held")

    module In = {
      let right = 1
    }
  }

  module type P = {
    module Mid = Sub
  }

  module O: P = {
    module Mid = Sub
  }
}

module Far: module type of Held.O = Held.O

module Twice = {
  module Sub = {
    type t = K(string)

    module In = {
      let right = 2
    }
  }

  module type P = {
    module In = Sub
  }

  module O: P = {
    module In = Sub
  }
}

module In: module type of Twice.O = Twice.O
