// The body of a recursive module names a module inside another of its group.
// That one has no value of its own yet: `Second.In` is a field, not an alias.
module type Holder = {
  module In: {
    let v: int
  }
}

module rec First: Holder = {
  module In = {
    let v = 2
  }
}
and Second: Holder = {
  module In = First.In
}

module Included = {
  include Second.In
}

let direct = Second.In.v
let included = Included.v
