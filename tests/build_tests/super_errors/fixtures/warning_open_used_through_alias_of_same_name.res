// `M0.t` inside `Same` stands for the `M0.t` outside of it, so the first three
// opens are used. Only the last one is not.
module Dep = {
  module M1 = {
    type t = D | E
    type r = {f: int}
  }
  module M2 = M1
}
module M0 = Dep.M2
module Same = {
  module M0 = M0
  let expression = {
    open Dep.M1
    (E: M0.t)
  }
  let pattern = (x: M0.t) => {
    open Dep.M1
    switch x {
    | D => 1
    | E => 2
    }
  }
  let field = (x: M0.r) => {
    open Dep.M1
    x.f
  }
  let unused = {
    open Dep.M1
    1
  }
}
