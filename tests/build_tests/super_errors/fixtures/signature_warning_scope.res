// A floating warning attribute of a signature ends with the signature.
@@warning("-27")
@deprecated("use int")
type old = int

module type Off = {
  @@warning("-3-8")
  let v: old
}
let deprecatedAfterOff = (a: old) => a
let partialAfterOff = x =>
  switch x {
  | Some(_) => 1
  }

module type On = {
  @@warning("+27")
  let v: int
}
let unusedAfterOn = x => 1

module type Error = {
  @@warnerror("+3")
  module type Inner = {
    @@warnerror("-3")
    @@warning("-3")
    let v: old
  }
}
let deprecatedAfterError = (a: old) => a

module M: {
  @@warning("-a")
  let v: old
} = {
  let v = 1
}
let deprecatedAfterModule = (a: old) => a

let inFunction = () => {
  module N: {
    @@warning("-3")
    let v: old
  } = {
    let v = 1
  }
  (N.v: old)
}
