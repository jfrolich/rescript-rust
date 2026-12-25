// The argument of `t0` is `t1`'s parameter, whose expansion is `int` only
// through `t0` itself.
type first<'a, 'b> = 'a
type g<'a> = int
type same<'a, 'b> = first<'a, ('a as 'b)>
type rec t0<'a> = (int as 'a)
and t1<'a> = (same<g<t1<'a>>, first<t0<'a>, t0<'a>>> as 'a)
