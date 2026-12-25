// With inlining between modules only the lowering inlines a call whose
// argument is a parameter, so it is the first to see the call of `Effects.fn`.
let load = x => {
  ignore(Through.call(x))
  import(Effects.other)
}
