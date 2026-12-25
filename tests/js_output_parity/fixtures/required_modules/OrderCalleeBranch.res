// The second branch is not asked about: the first one has no arity.
@val external log: 'a => unit = "console.log"
let load = (c, g) => {
  let _unused = () => (c ? g : Effects.Sub.f)(3)
  import(Effects.other)
}
log("done")
