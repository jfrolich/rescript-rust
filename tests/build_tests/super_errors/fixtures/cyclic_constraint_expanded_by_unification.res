// To compare `int` with the constraint `t2` is to expand `t2`, which is
// `t1<int>`. OCaml's compiler overflows its stack here.
type rec t1<'p0> = 'p0 constraint 'p0 = t2
and t2 = t1<int>
