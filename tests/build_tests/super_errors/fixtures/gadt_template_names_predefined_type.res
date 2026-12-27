// As gadt_guard_names_predefined_type, for a value in a template string.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, w: t<a>, x: a, k) =>
  switch w {
  | Str => `v: ${k ? x : 2}`
  | _ => ""
  }
Console.log(f(Str, "s", true))
