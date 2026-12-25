// error-output-parity: with -bs-no-builtin-ppx, nothing drops the suffix of 1l
let f = x =>
  switch x {
  | 1l => 1
  | _ => 2
  }
