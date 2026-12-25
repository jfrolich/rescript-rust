// The signature promises the tag `b`.
module M: {
  type t = private [> #a | #b]
} = {
  type t = [#a]
}
