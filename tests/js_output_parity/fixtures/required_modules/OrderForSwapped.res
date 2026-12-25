// The import is compiled first.
@val external log: 'a => unit = "console.log"
let f = n =>
  for i in { let _ = import(Effects.other); n } to { let _ = Effects.k; n + 3 } {
    log(i)
  }
