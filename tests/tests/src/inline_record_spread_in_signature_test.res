// A spread in the inline record of a constructor that a signature declares: an interface,
// a module type, the parameter of a functor, a recursive module and `module type of`.
open Mocha
open Test_utils

module I = Inline_record_spread_in_signature

let area = (shape: I.shape) =>
  switch shape {
  | Circle({x, radius, ?label}) => (x + radius, label)
  | Square(r) =>
    r.count = r.count + 1
    (r.side + r.x + r.count, Some(r.color))
  | Plain({x}) => (x, None)
  | Named(names) => (0, Some(names["name"]))
  }

let secret = (I.Hidden({x, secret})) => x + secret

module type S = {
  type r = {a: int}
  type t = X({...r, b: int}) | Y
  let v: t
}

module M: S = {
  type r = {a: int}
  type t = X({...r, b: int}) | Y
  let v = X({a: 1, b: 2})
}

module Sum = (
  A: {
    type r = {a: int}
    type t = X({...r, b: int}) | Y
    let v: t
  },
) => {
  let sum = switch A.v {
  | X({a, b}) => a + b
  | Y => 0
  }

  let more = switch A.v {
  | X(r) => A.X({...r, a: 10})
  | Y => A.Y
  }

  let more = switch more {
  | X({a, b}) => a + b
  | Y => 0
  }
}

module MSum = Sum(M)

module rec Tree: {
  type node = {value: int}
  type rec t = Leaf | Node({...node, left: t, right: t})
  let sum: t => int
} = {
  type node = {value: int}
  type rec t = Leaf | Node({...node, left: t, right: t})

  let rec sum = t =>
    switch t {
    | Leaf => 0
    | Node({value, left, right}) => value + sum(left) + sum(right)
    }
}

module type Copy = {
  include module type of M
}

module CopySum = (C: Copy) => {
  let sum = switch C.v {
  | X({a, b}) => a * 10 + b
  | Y => 0
  }
}

module Copied = CopySum(M)

describe(__MODULE__, () => {
  test("an interface", () => {
    eq(__LOC__, area(Circle({x: 1, radius: 2, label: "l"})), (3, Some("l")))
    eq(__LOC__, area(Square({side: 1, x: 2, color: "red", count: 3})), (7, Some("red")))
    eq(__LOC__, area(Plain({x: 4})), (4, None))
    eq(__LOC__, area(Named({"name": "n"})), (0, Some("n")))
    let I.Boxed({value, count}) = I.Boxed({value: [Some(1)], count: 1})
    eq(__LOC__, (value, count), ([Some(1)], 1))
    eq(__LOC__, secret(I.hide(2)), 3)
  })
  test("a module type, a functor and a recursive module", () => {
    eq(__LOC__, (MSum.sum, MSum.more, Copied.sum), (3, 12, 12))
    let leaf = Tree.Leaf
    eq(
      __LOC__,
      Tree.sum(Node({value: 1, left: Node({value: 2, left: leaf, right: leaf}), right: leaf})),
      3,
    )
  })
})
