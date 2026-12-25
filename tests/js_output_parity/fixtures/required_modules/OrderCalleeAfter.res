// The same with the `import` in an argument: the pass is still the first.
@val external log: 'a => unit = "console.log"
let load = () => {
  let _unused = () => Effects.Sub.make(Obj.magic(import(Effects.other)))
  1
}
log("done")
