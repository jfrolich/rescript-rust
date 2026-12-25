@@warning("-5")
let later = f => {
  ignore(f)
  f(1) + 1
}
@@warning("+5")
let after = f => {
  f->ignore
  f(1, 2) + 1
}
