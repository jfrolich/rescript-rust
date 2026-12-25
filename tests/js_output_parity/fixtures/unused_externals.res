// An external value of a module that is used for nothing leaves no text, but
// its module is still loaded. The binding of the import is renamed where a
// variable has its name.
@module("ext") external value: int = "value"
@module("ext-default") external default: int = "default"
@module("ext-function") external f: int => int = "f"
@module("ext-read") external read: int = "read"
@val external use: 'a => unit = "use"

let unused = () => {
  use(1)
  ignore(value)
  ignore(default)
  ignore(f)
}
let both = () => {
  ignore(read)
  use(read)
}
let \"Ext" = 1
let shadowed = \"ExtDefault" => use(\"ExtDefault")

// Externals with a relative path are values of their module. They are
// compiled and then dropped where the module does not export them.
module Dropped: {
  let b: int
} = {
  @module("./dropped.js") external a: int = "a"
  @module("./called.js") external c: int => int = "c"
  @module("../whole.js") external d: {"a": int} = "default"
  let b = 1
}
let localModule = () => {
  module Local = {
    @module("./local.js") external a: int = "a"
    let b = a
  }
  use(2)
}
@module("./exported.js") external exported: int = "exported"
%%private(let read = exported)
%%private(let later = () => exported)
