type r = {mutable k: int}
let r = {k: 1}
module M = {
  let k = r.k
}
let set = () => r.k = 5
set()
let k = r.k
