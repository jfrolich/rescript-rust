// A type behind an alias: of a unit, of a module in one, of an alias, and of this unit.
module A = Far
module B = A
@genType module C = B
module D = A.N
module E = D.Deep
@genType let written = (x: C.t, y: B.N.d<A.t>, z: E.t) => (x, y, z)
@genType let inferred = (B.same, E.one, C.N.Deep.one)
@genType type named = A.u<D.d<C.t>, E.t>
module Own = {
  @genType type t = {own: int}
  module In = {
    type t = int
    let one: t = 1
  }
}
module F = Own
@genType module G = F.In
module H = {
  module I = G
  @genType let written = (x: I.t, y: F.t) => (x, y)
}
@genType let through = (H.I.one, H.written, G.one)
