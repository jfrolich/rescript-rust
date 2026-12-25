// Two errors: the first one compiled is reported.
external has: dict<int> => bool = "%dict_has"

let f = d => {
  while true {
    ignore(import(Lowering_errors_dep.Inner.other))
  }
  has(d)
}
