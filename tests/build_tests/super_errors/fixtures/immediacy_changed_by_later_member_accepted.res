// The manifest of `t1` is `int` when `t1` is read, and `i<m<int, int>>` once
// `t0` is: no longer the name of an immediate type.
type g<'a> = int
type i<'a> = 'a
type m<'a, 'b> = g<('a as 'b)>
type rec t0<'a> = m<t1<'a>, i<m<int, int>>>
and t1<'a> = (int as 'x)
