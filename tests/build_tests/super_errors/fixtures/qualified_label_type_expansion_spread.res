// The spread record has the type `e0 = r0`.
type r0 = {k: int, l: int}
type e0 = r0
module O = {type r8 = {k: int}}
let y = (x: e0) => {...x, O.k: 1}
