// The type of a spread is told by its path, not by its name.
type t = {x: int}
module Second = {
  type t = t
  module Third = {
    type t = t
    type q = {...t, y: int}
    let v: q = {x: 1, y: 2}
  }
}
module Holder = {
  module T = {type t = {x: int}}
  module Second = {
    module T = {type t = T.t}
    module Third = {
      module T = {type t = T.t}
      type q = {...T.t, y: int}
      let v: q = {x: 3, y: 4}
    }
  }
}

// A spread in the inline record of an exception.
exception Spread({...t, y: int})
let spread = Spread({x: 1, y: 2})
module Declared = {
  exception E({x: int})
  type t = {x: int}
}
module Alias = Declared
exception SpreadOfAlias({...Alias.t, y: int})
let ofAlias = SpreadOfAlias({x: 1, y: 2})
let read = exn =>
  switch exn {
  | Spread({x, y}) | SpreadOfAlias({x, y}) => x + y
  | Alias.E({x}) => x
  | _ => 0
  }
