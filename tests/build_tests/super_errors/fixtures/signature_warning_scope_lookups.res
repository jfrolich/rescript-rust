// The use of a deprecated module and a name an open shadows are reported after the lookup.
// They get the warnings of the signature the lookup stands in, not of what follows it.
@deprecated("use B") module Old = {type t = int}
module A = {type t = int}
type t = string

module type OpenInside = {
  @@warning("-44")
  open A
  let quiet: t
}

module UsedInside = {
  open A
  module type S = {
    @@warning("-44")
    let x: t
  }
}

module type DeprecatedInside = {
  @@warning("-3")
  let quiet: Old.t
}

module type Control = {
  let loud: Old.t
  open A
  let x: t
}
