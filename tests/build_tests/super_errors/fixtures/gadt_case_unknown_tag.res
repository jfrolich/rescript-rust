// The matched type has no tag `#C`; the case also names a GADT constructor.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, y: [< #A | #D | #E]) =>
  switch (x, y) {
  | (Int, #C) => 1
  | _ => 2
  }
