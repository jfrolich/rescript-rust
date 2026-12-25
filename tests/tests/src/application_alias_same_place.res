// The first items have the places, and so the stamps, of those of
// application_alias, and are other modules: neither the functor nor the
// argument of `Id2(X).Y` may be taken for these.
module type S = {
  module I: {
    type s
    type c = {k: s}
    let v: s
    let c: c
  }
}
module Id2 = (_: S) => {
  module Y = {
    module I = {
      type c = {k: string}
    }
  }
}
module X = {
  module I = {
    type s = string
    type c = {k: s}
    let v = "reader"
    let c = {k: "reader"}
  }
}
module Mine = Id2(X)
module R = Application_alias.F(Application_alias.X)
let theirs: Application_alias.X.I.c = R.A1.Y.I.c
let k: int = R.A1.Y.I.c.k
let ofUnit: int = Application_alias.M.A1.Y.I.c.k
let mine: Mine.Y.I.c = {k: X.I.c.k}
