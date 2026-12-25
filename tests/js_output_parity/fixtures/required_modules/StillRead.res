@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
log(Effects.cell)
log("done")
