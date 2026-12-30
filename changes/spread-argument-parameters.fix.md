- A type parameter inside the argument of a record spread is a parameter in every use
  of the type. With `type s<'a> = {b: array<'a>}` and
  `type t<'a> = {...s<('a, int)>}`, a program could use `t` with one type only: a
  second use was refused, or its type could not be generalized. A value that gives `b`
  another type than `t` says is refused now, where it was accepted in some programs:
  `let v: t<string> = {b: [(1, 1)]}` has to be written as a `t<int>`.
  A spread through an abbreviation with another number of parameters than the record is
  refused too when a field needs them, as by the OCaml compiler: with
  `type p<'a, 'b> = {x: 'a, y: int}` and `type q<'a> = p<int, 'a>`, write
  `...p<int, string>` in place of `...q<string>`.
