// The dropped function has a call of a function in a submodule, which asks for
// no import: the module is loaded by `load`.
@val external see: string => unit = "see"
%%private(
  let unused = () => {
    see("unused")
    ignore(Lazily.Sub.f(3))
    1
  }
)
let load = () => import(Lazily.other)
see("StaysLazy")
