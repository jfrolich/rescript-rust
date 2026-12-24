// `t2` and `t0` are declared after the use that breaks the constraint.
type rec t1 = {x: t2<int>}
and t2<'p0> = array<'p0> constraint 'p0 = t0
and t0 = bool
