// The valid neighbour of gadt_case_unknown_tag.res.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, y: [< #A | #D | #E]) =>
  switch (x, y) {
  | (Int, #D) => 1
  | _ => 2
  }
