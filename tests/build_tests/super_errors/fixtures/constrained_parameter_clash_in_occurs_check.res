// The occurs check of `'a` expands a type whose argument is no instance.
type g<'a> = int
type p1<'a, 'b> = 'a
type m<'a, 'b> = g<array<'b> as 'a>
type un<'a, 'b> = p1<'a, int as 'a>

type rec t0<'a> = un<'a, un<'a, int>>
and t1<'a> = m<'a, g<t0<'a>>>
