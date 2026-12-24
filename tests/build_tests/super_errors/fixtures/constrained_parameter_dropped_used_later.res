type rec t1<'p0> = int constraint 'p0 = int
and ok = {y: t1<int>}
and t0 = {x: t1<string>}
