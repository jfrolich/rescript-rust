open Mocha
open Test_utils

module A = Recursive_module_own_name

module Show = (X: module type of Recursive_module_own_name.M) => {
  let f = (x: X.t) =>
    switch x {
    | X.Leaf(s) => s
    | X.Node(n) => A.M.show(n)
    }
}
module Shown = Show(A.M)

// The payload of `Node` is the type of `A.M`, whatever `t` is here.
module Other: module type of Recursive_module_own_name.M = {
  type t = Leaf(string) | Node(A.M.t)
  let show = x =>
    switch x {
    | Leaf(s) => "other " ++ s
    | Node(n) => "other " ++ A.M.show(n)
    }
}
module ShownOther = Show(Other)

module Left = (X: module type of Recursive_module_own_name.Around.Left) => {
  let names = (x: X.t) => (
    x.name,
    x.own->Option.map((l: A.Around.Left.t) => l.name),
    x.other->Option.map(A.Around.Right.name),
  )
  let depth = (x: X.Inner.i) =>
    switch x {
    | X.Inner.One(_) => 1
    | X.Inner.More(i) => A.Around.Left.Inner.depth(i) + 1
    }
}
module OfLeft = Left(A.Around.Left)

describe(__MODULE__, () => {
  test("the payload keeps the type of the recursive module", () => {
    eq(__LOC__, Shown.f(A.M.Node(A.M.Node(A.M.Leaf("k")))), "nk")
    eq(__LOC__, ShownOther.f(Other.Node(A.M.Leaf("k"))), "k")
    eq(__LOC__, Other.show(Other.Node(A.M.Leaf("k"))), "other k")
  })

  test("a record, a sibling and a module inside", () => {
    let leaf: A.Around.Left.t = {name: "leaf", own: None, other: None}
    let left: A.Around.Left.t = {
      name: "left",
      own: Some(leaf),
      other: Some(A.Around.Right.Right(leaf)),
    }
    eq(__LOC__, OfLeft.names(left), ("left", Some("leaf"), Some("leaf")))
    eq(__LOC__, OfLeft.depth(A.Around.Left.Inner.More(A.Around.Left.Inner.One(left))), 2)
  })
})
