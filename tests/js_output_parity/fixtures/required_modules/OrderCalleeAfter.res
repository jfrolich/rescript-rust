// The arity of the callee is asked for after the arguments.
@val external log: 'a => unit = "console.log"
let load = () => {
  let _unused = () => Effects.Sub.make(Obj.magic(import(Effects.other)))
  1
}
log("done")
