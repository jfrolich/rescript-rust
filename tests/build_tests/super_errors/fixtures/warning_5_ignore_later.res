let later = f => {
  ignore(f)
  f(1) + 1
}
let never = f => ignore(f)
let value = f => {
  ignore(f)
  f + 1
}
