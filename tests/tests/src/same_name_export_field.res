// The export `k` is the last binding of the name, read after the field
// changed. The `k` of `M` has the same initialiser and another value.
type r = {mutable k: int}
let r = {k: 1}
module M = {
  let k = r.k
}
r.k = 5
let k = r.k
