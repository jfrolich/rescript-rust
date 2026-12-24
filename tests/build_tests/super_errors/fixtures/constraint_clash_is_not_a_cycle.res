// `string` is no pair, so `a0` does not expand, and is not cyclic.
type rec t0<'p0> = 'p0 constraint 'p0 = (string, a0)
and a0 = t0<string>
