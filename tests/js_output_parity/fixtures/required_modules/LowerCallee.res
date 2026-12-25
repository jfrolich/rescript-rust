// The call is neither the last expression nor bound, so that only its lowering
// asks for the arity of the callee: a flat `make` is read without asking.
let load = () => {
  ignore(Effects.Sub.make(3))
  import(Effects.other)
}
