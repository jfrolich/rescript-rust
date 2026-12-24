// The import that nothing reads does not shadow the global of the same name.
@val external log: 'a => unit = "console.log"
@val external global: int = "Effects"
module type T = {
  let used: int
}
let _ = module(Effects: T)
log(global)
