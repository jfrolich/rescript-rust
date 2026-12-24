@val external log: 'a => unit = "console.log"
let _ = Effects.used
let load = async () => {
  module M = await Effects
  M.other
}
%%private(let sub = () => Effects.Sub.value)
log("done")
