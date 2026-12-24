// Only the arity of the callee is asked for: a flat `make` is read without.
@val external log: 'a => unit = "console.log"
let load = () => {
  let _unused = () => Effects.Sub.make(3)
  import(Effects.other)
}
log("done")
