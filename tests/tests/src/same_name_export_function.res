type r = {mutable k: int}
let r = {k: 1}
let f = () => {
  let k = r.k
  k
}
module M = {
  let k = r.k
}
let before = f()
r.k = 5
let k = r.k
