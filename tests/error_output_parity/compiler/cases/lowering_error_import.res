// A dead import is not an error: the Lambda passes remove it before the lowering.
let dead = () =>
  if false {
    ignore(import(Lowering_errors_dep.Inner.other))
  }

let made = () => import(Lowering_errors_dep.Inner.make)
let other = () => import(Lowering_errors_dep.Inner.other)
