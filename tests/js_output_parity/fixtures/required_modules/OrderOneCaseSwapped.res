// The default comes before the case.
@val external log: 'a => unit = "console.log"
let f = x =>
  switch x {
  | "a" =>
    let _ = import(Effects.other)
    log(1)
  | _ =>
    let _ = Effects.k
    log(2)
  }
