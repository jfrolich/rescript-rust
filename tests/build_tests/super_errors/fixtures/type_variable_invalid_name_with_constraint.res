module type S = {
  type t<'a>
}
module M: S with type t<'\"1a"> = array<'\"1a"> = {
  type t<'a> = list<'a>
}
