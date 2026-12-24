// The static use is compiled first.
@val external log: 'a => unit = "console.log"
let f = n =>
  for i in { let _ = Effects.k; n } to { let _ = import(Effects.other); n + 3 } {
    log(i)
  }
