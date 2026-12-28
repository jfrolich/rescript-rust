// What an open brings has the name of its module, and hides what was there.
type t = int
module M = {
  type t = string
  type v<'a> = array<'a>
}
@genType let before = (x: t) => x
open! M
@genType let after = (x: t, y: v<t>) => (x, y)
@genType type u = v<t>
module N = {
  open! Far
  @genType let inside = (x: t, y: N.d<u<t, mine>>) => (x, y)
}
@genType let last = (x: t) => (x, N.inside)
