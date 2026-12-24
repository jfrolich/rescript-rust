// The first to ask decides: the member is compiled before `import` here, and
// after it in AskedAfter, where OCaml loses the static import.
@val external log: 'a => unit = "console.log"
let _ = Effects.used
let load = () => import(Effects.other)
log("done")
