// The valid neighbour of gadt_case_tag_argument.res.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, y: [#A(int) | #B]) =>
  switch (x, y) {
  | (Int, #A(n)) => n + 1
  | (Str, #A(n)) => n + 2
  | (_, #B) => 3
  }
Console.log(f(Int, #A(5)))
