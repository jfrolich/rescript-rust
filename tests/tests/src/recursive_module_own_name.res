// In `M`, `t` is the item of the module and `M.t` is a name that starts at the
// group. In the module type of `M` only the first is the new module's own.
module rec M: {
  type t = Leaf(string) | Node(M.t)
  let show: t => string
} = {
  type t = Leaf(string) | Node(M.t)
  let show = x =>
    switch x {
    | Leaf(s) => s
    | Node(n) => "n" ++ M.show(n)
    }
}

module Around = {
  module rec Left: {
    type t = {name: string, own: option<Left.t>, other: option<Right.t>}
    module Inner: {
      type i = One(Left.t) | More(Left.Inner.i)
      let depth: i => int
    }
  } = {
    type t = {name: string, own: option<Left.t>, other: option<Right.t>}
    module Inner = {
      type i = One(Left.t) | More(Left.Inner.i)
      let depth = x =>
        switch x {
        | One(_) => 1
        | More(i) => Left.Inner.depth(i) + 1
        }
    }
  }
  and Right: {
    type t = Right(Left.t)
    let name: t => string
  } = {
    type t = Right(Left.t)
    let name = (Right(l)) => l.name
  }
}

module InTheSameUnit = (X: module type of Around.Left) => {
  let own = (x: X.t): option<Around.Left.t> => x.own
}
