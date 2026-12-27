// The attribute of an item in a signature is read whether or not a signature before it
// has a `@@warning`. Only the uses named `loud` have a warning.
@deprecated("use int") type old = int
module A = {type t = int}

module type ModuleAlone = {@warning("-3") module M: {let quiet: old}}
module type OpenAlone = {
  @warning("-33") open A
  let v: int
}

module type NoDeprecated = {
  @@warning("-3")
  let quiet: old
}
module type Module = {@warning("-3") module M: {let quiet: old}}
module type Include = {@warning("-3") include {let quiet: old}}

module type NoUnusedOpen = {
  @@warning("-33")
  let v: int
}
module type Open = {
  @warning("-33") open A
  let v: int
}

module type Control = {
  let loud: old
  open A
}

module type Substituted = {type z} with type z := old
