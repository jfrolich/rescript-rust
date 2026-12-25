// The call is the result of a function, so a pass asks for the arity of its
// callee. `LowerCallee.res` is the call that only its lowering asks for.
@val external log: 'a => unit = "console.log"
let load = () => {
  let _unused = () => Effects.Sub.make(3)
  import(Effects.other)
}
log("done")
