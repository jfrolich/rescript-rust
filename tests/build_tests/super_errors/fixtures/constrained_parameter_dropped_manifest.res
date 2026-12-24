// The manifest of `t1` drops the constrained parameter.
type rec t0 = t1<string>
and t1<'p0> = int constraint 'p0 = int
