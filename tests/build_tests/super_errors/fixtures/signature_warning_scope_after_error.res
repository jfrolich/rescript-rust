// The warning state comes back when an error leaves the signature.
@deprecated("use int")
type old = int
let before = (a: old, unused) => a

module type S = {
  @@warning("-a")
  let v: missing
}
