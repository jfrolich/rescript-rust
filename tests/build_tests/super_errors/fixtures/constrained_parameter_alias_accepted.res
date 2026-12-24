// Each use satisfies the constraint through another name of the type: no
// error.
type l<'b> = list<'b>

type rec t1 = {x: t2<t0>, y: t2<bool>, z: t3<bool, unit>, w: t4<list<int>>}
and t2<'p0> = array<'p0> constraint 'p0 = t0
and t3<'p0, 'p1> = ('p1, t0 as 'p0)
and t4<'p> = 'b constraint 'p = l<'b>
and t0 = bool

let v: t1 = {x: [true], y: [false], z: ((), true), w: 1}
let b: array<bool> = v.x
let n: int = v.w
