// The cases name every tag of `y`, so its type is closed and the last case
// needs no test and no `Match_failure`.
type rec t<_> = Int: t<int> | Str: t<string>

let f = (type a, x: t<a>, y) =>
  switch (x, y) {
  | (Int, #A) => 1
  | (Str, #A) => 3
  | (_, #B) => 2
  }
