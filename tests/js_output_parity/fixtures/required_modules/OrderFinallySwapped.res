// The finaliser comes before the handler.
@val external log: 'a => unit = "console.log"
let f = g =>
  try g() catch {
  | _ =>
    let _ = import(Effects.other)
    1
  } finally {
    let _ = Effects.k
    log(2)
  }
