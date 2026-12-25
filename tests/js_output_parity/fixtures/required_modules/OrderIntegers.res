// The default comes before the cases.
@val external log: 'a => unit = "console.log"
let f = n =>
  switch n {
  | 1 => 10
  | 2 => 20
  | 3 =>
    let _ = Effects.k
    30
  | _ =>
    let _ = import(Effects.other)
    40
  }
let rec g = n =>
  switch n {
  | 1 => 10
  | 2 => 20
  | 3 => g(n + 1)
  | _ =>
    let _ = import(Effects.other)
    40
  }
