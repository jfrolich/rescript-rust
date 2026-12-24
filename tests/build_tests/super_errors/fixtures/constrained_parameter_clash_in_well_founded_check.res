// The check that a definition is well founded meets an argument that is no
// instance, and leaves it to the check of the parameters.
type g<'a> = int
type p1<'a, 'b> = 'a
type i<'a> = 'a

type rec t0<'a, 'b> = g<(t1<int, i<'b>>, array<'b> as 'a)>
and t1<'a, 'b> = (int as 'a, g<t2<i<'b>, i<'b>>>)
and t2<'a, 'b> = g<('a as 'b, t0<'a, p1<'b, t2<'a, 'b>>>)>
