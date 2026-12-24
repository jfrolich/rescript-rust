// A module with an effect, which has to run also when nothing of it is left.
@val external log: 'a => unit = "console.log"
log("Effects")
let used = 1
let other = 2
let fn = x => {
  log(x)
  x + 1
}
module Sub = {
  let value = log("Sub")
}
type t = {mutable count: int}
let cell = {count: 1}
