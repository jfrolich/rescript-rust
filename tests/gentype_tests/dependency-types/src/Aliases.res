// Aliases of units in packages, with and without a namespace, and of modules in them.
module P = Plain
module In = P.In
module S = Spaced.Shape
module Again = S
module My = MySpaced.Shape
@genType let plain = (x: P.free, y: P.v<In.t>) => (x, y)
@genType let spaced = (x: Again.free, y: S.In.t) => (x, y)
module Nested = {
  module F = Flat
  module E = Main.In
  @genType let nested = (x: F.v<My.free>, y: E.t, z: Again.v<In.t>) => (x, y, z)
}
@genType let through = Nested.nested
