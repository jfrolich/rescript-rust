// As gadt_guard_names_predefined_type, for a condition.
type rec t<_> = Bool: t<bool> | Str: t<string>
let f = (type a, w: t<a>, x: a, k) =>
  switch w {
  | Bool => if (k ? x : 2) { 1 } else { 0 }
  | _ => 0
  }
Console.log(f(Bool, true, true))
