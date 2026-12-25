// The implementation has the tag `c`, which the signature closes out.
module M: {
  type t = private [< #a | #b > #a]
} = {
  type t = [#a | #b | #c]
}
