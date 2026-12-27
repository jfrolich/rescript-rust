// An error leaves the signature. What was looked up before it has the signature's warnings.
@deprecated("use B") module Old = {type t = int}
module A = {type t = int}
type t = string

module type S = {
  @@warning("-3-44")
  let quiet: Old.t
  open A
  let x: t
  let y: missing
}
