// The use of `t2` is below a record, or dropped by the abbreviation.
type rec t1<'p0> = 'p0 constraint 'p0 = t2
and t2 = {x: t1<t2>}

type rec u1<'p0> = int constraint 'p0 = u2
and u2 = u1<int>
let one: u2 = 1
