// The guard is typed against `bool`. In this case `a` is `bool` too, but the error
// names what the guard expects, not the type of the branch before it.
type rec t<_> = Bool: t<bool> | Str: t<string>
let f = (type a, w: t<a>, x: a) =>
  switch w {
  | Bool if (try x catch { | _ => 2 }) => 1
  | _ => 0
  }
Console.log(f(Bool, true))
