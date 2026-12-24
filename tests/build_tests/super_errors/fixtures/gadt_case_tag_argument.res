// A case that names a GADT constructor relates the tag's argument to the
// matched value, so `n` is a string here.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, y: [< #A(string) | #B]) =>
  switch (x, y) {
  | (Int, #A(n)) => n + 1
  | _ => 2
  }
Console.log(f(Int, #A("s")))
