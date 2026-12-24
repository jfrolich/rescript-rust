// The body of `t2` ties its first parameter to `t0`.
type rec t0 = bool
and t1 = t2<int, unit>
and t2<'p0, 'p1> = ('p1, t0 as 'p0)
