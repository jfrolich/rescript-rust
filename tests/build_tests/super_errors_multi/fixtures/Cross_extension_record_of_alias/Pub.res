module M = Hub.X
let field = e =>
  switch e {
  | M.Ex({h}) => h
  | _ => assert(false)
  }
