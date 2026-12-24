// The passes ask for the arity of a dropped function's result, or for the body
// of what it calls, before `import` is compiled: the import is static.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
%%private(let result = () => Effects.used)
log("done")
