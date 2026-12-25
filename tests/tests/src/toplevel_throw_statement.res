// Never imported: it throws. The unit still declares and exports every name.
let before = Math.random()
let () = if before < 2. {
  throw(Not_found)
}
let after = before
module M = {
  let inner = after
}
