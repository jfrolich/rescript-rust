type t0 = bool

type rec ok = {y: t2<t0>, z: t2<bool>}
and t1 = {x: t2<int>}
and t2<'p0> = array<'p0> constraint 'p0 = t0
