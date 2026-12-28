- A type parameter inside the argument of a record spread is a parameter in every use
  of the type. With `type s<'a> = {b: array<'a>}` and
  `type t<'a> = {...s<('a, int)>}`, a program could use `t` with one type only: a
  second use was refused, or its type could not be generalized. A value that gives `b`
  another type than `t` says is refused now, where it was accepted in some programs:
  `let v: t<string> = {b: [(1, 1)]}` has to be written as a `t<int>`.
