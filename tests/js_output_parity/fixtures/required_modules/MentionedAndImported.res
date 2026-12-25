// Here `import` is the first to ask, so the module has no static import and its
// name is free.
@val external log: 'a => unit = "console.log"
module type T = {
  let used: int
}
let _ = module(Effects: T)
let load = () => import(Effects.other)
let \"Effects" = log("local")
