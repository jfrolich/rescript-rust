// As gadt_guard_names_predefined_type, for the bound of a loop.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, w: t<a>, x: a, k) =>
  switch w {
  | Int =>
    for i in 1 to k ? x : "s" {
      Console.log(i)
    }
  | _ => ()
  }
f(Int, 2, true)
