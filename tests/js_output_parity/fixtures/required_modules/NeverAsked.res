// These read nothing from the module.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
module Alias = Effects
%%private(let set = () => Effects.cell.count = 3)
log("done")
