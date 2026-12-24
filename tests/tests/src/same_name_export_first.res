// Here the export is the earlier of the two.
type r = {mutable k: int}
let r = {k: 1}
let k = r.k
r.k = 5
module M = {
  let k = r.k
}
