type t = A | B(int) | C(int, int) | D | E(string)
@val external ext: 'a => int = "ext"
exception Bad(int)
@val external keep: (unit => unit) => unit = "keep"
@val external bump: unit => unit = "bump"
@inline
let f0 = (first, x, y, m, g, k) =>
  {
  let z = switch (first, x, y) {
  | (true, _, _) => ext(k(x, y))
  | (_, A, A) => 3
  | (false, B(a), D) | (false, D, B(a)) if m > 50 => m > 50 ? a : switch (y, x) { | (B(b), C(_, _)) | (C(b, _), B(_)) if ext(b) > 0 => b + m | (D, _) | (_, D) => a + ext(m) | _ => k(x, x) }
  | (false, C(a, _), D) | (false, D, C(_, a)) if g => 7
  | (false, B(a), E(_)) | (false, E(_), B(a)) => switch (y, x) { | (B(b), C(_, _)) | (C(b, _), B(_)) if ext(b) > 0 => b + m | (D, _) | (_, D) => a + ext(m) | _ => k(x, x) }
  | (_, C(a, 4), C(_, _)) | (_, C(_, _), C(4, a)) if ext(a) > 1 => {bump(); ext(a) + m}
  | _ => k(x, y)
  }
  z + ext(z)
  }
@inline
let f1 = (first, x, y, m, g, k) =>
  try {
  switch (first, x, y) {
  | (_, A, A) => k(A, D)
  | (_, B(a), E(_)) | (_, E(_), B(a)) if g => a + m
  | _ => m + m
  }
  } catch { | Bad(q) => q }
let zero = (_, _) => 0
@inline
let h0 = (x, y) =>
  f1(true, x, y, 10, false, zero)
