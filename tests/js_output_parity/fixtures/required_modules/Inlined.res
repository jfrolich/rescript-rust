// With inlining between modules the body of `call` asks for Effects.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
%%private(let call = () => Through.call(1))
%%private(let read = () => Through.read())
log("done")
