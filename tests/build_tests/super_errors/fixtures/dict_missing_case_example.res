// The warning gives an example where OCaml's compiler does not come to a dict
// pattern: no case has a guard, or the example has none.
type t = A | B

let unguarded = (d: dict<int>, p: t) =>
  switch (d, p) {
  | (dict{"k": ?Some(x)}, A) => x
  | (dict{"k": ?_}, A) => 0
  }

let elsewhere = (d: dict<int>, p: t, n) =>
  switch (p, d) {
  | (A, dict{"k": 1}) if n > 3 => 0
  | (A, _) => 1
  }

let guarded = (d: dict<int>, p: t, n) =>
  switch (p, d) {
  | (B, _) if n > 3 => 0
  | (A, _) => 1
  }
