type rec t1 = {x: t2<int>}
and t2<'p0> = array<t0> constraint 'p0 = t0
and t0 = bool

let v: t1 = {x: [true]}
let n: array<int> = v.x
