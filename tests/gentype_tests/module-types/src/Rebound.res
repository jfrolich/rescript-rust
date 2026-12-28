// The last value of a name is exported, with the types of its place.
module M = {
  type t = {m: int}
}
@genType let x = (y: M.t) => y.m
module N = {
  type t = {n: string}
  module M = {
    type t = {inner: int}
  }
  @genType let x = (y: M.t, z: t) => (y, z)
}
@genType let x = (N.x, x)
module K = {
  module M = N.M
  @genType let x = (y: M.t, z: N.t) => (y, z)
}
