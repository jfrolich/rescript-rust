// Nothing reads Effects or asks for it: it is imported because the source names
// it, and the import takes the name, so the constant is `Effects$1`.
@val external log: 'a => unit = "console.log"
module type T = {
  let used: int
}
let _ = module(Effects: T)
let \"Effects" = log("local")
log("done")
