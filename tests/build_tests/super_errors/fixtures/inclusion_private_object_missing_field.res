// The signature promises the field `b`.
module M: {
  type t = private {.. "a": int, "b": int}
} = {
  type t = {"a": int}
}
