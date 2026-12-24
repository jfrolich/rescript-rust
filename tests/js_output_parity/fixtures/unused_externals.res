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
