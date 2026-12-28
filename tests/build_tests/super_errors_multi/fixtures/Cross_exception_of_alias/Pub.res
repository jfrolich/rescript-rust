module M = Hub.X
let payload = (e: exn) =>
  switch e {
  | M.E(k) => k
  | _ => assert(false)
  }
