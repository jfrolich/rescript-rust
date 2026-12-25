// A GADT constructor below an exception refines types in its case, in a
// `switch` and in a `try`.
type rec t<_> = Int: t<int> | Str: t<string>
type rec e = E(t<'b>, 'b): e
exception X(e)
let f = g =>
  switch g() {
  | n => n
  | exception X(E(Int, n)) => n + 1
  }
let h = g =>
  try g() catch {
  | X(E(Int, n)) => n + 1
  | X(E(Str, _)) => 2
  | _ => 3
  }
