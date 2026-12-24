// `t2` is the constraint of the parameter it is given to.
type rec t1<'p0> = 'p0 constraint 'p0 = t2
and t2 = t1<t2>
