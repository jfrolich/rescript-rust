@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
let _ = Effects.used
log("done")
