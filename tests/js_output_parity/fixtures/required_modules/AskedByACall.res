@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
%%private(let call = () => Effects.fn(1))
log("done")
