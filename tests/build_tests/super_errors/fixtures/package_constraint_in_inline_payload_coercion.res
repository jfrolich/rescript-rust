module type P1 = {module type R = {type t}
module Q: R}
module type P2 = {module type R = {type t}
module Q: R}
type narrow = A({f: module(P1 with type Q.t = int)})
type wide = A({f: module(P2 with type Q.t = int)}) | B
let f = (x: narrow) => (x :> wide)
