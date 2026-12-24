// The finaliser comes before the handler.
@val external log: 'a => unit = "console.log"
let f = g =>
  try g() catch {
  | _ =>
    let _ = Effects.k
    1
  } finally {
    let _ = import(Effects.other)
    log(2)
  }
