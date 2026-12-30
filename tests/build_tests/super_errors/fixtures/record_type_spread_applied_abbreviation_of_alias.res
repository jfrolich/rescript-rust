module M = {type t<'a> = {x: 'a}
type u<'b> = t<array<'b>>}
module N = M
type q = {...N.u<int>, z: int}
let v: q = {x: [1], z: 1}
