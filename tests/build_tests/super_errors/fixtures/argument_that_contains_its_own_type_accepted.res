// The parameter of `t0` is a type that names `t0` with that parameter: copying
// the body keeps the use of `t0` in it.
type first<'a, 'b> = 'a
type same<'a, 'b> = first<'a, ('a as 'b)>
type rec t0<'a> = (same<int, t0<'a>> as 'a)
