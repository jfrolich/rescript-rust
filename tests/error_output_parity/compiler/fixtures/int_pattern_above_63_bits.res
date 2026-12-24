// error-output-parity: Typecore.Literal_overflow in a pattern
let f = x =>
  switch x {
  | 4611686018427387905 => 1
  | _ => 2
  }
