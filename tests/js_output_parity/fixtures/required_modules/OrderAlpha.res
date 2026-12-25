// Only the pass that looks up the arities of callees reads the module here.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
%%private(
  let unused = () => {
    log(Effects.Sub.f(3))
    1
  }
)
log("done")
