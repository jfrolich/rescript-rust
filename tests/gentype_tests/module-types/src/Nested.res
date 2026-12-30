// A type has another name outside of its module than in it.
type t = {outer: int}
@genType let first = (x: t) => x.outer
module M = {
  @genType let around = (x: t) => x
  type t = A | B(int)
  @genType let own = (x: t) => x
  @genType let inferred = (A, around)
  module N = {
    @genType type t<'a> = {n: 'a, m?: int}
    @genType let written = (x: t<'k>, y: 'l, ~z=1) => (x, y, z)
    @genType let made = x => {n: x}
  }
  @genType type u = N.t<t>
  @genType let after = N.made(B(1))
}
@genType let second = (x: t, y: M.t, z: M.N.t<M.u>) => (x, y, z)
@genType let again = (M.around, M.after, M.A)
module T = {
  type t = string
}
@genType let third = (x: T.t, y: M.t) => (x, y)
