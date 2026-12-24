// An object that is a statement is printed in parentheses: js_dump.ml,
// `exp_need_paren`. A block of values prints as an object or as an array.
@val external num: unit => int = "num"
@val external use: 'a => unit = "use"

type record = {a: int, b: int}
type variant = Payload(int) | Inline({x: int, y: int}) | Other
exception Failed(int)

let record = () => {
  let r = {a: num(), b: num()}
  ignore(r.a)
  num()
}
let tuple = () => {
  let t = (num(), num())
  ignore((t, 1))
  num()
}
let payload = () => {
  let v = Payload(num())
  ignore(typeof(v))
  num()
}
let inline = () => {
  let v = Inline({x: num(), y: num()})
  ignore(typeof(v))
  num()
}
let failed = () => {
  let e = Failed(num())
  ignore((e, 1))
  num()
}
let updated = (r: record) => {
  let s = {...r, a: num()}
  ignore(s.b)
  num()
}
let polymorphic = () => {
  let v = #circle(num())
  ignore((v, 1))
  num()
}
let inFunction = () => {
  let r = {a: num(), b: num()}
  ignore(() => r)
  num()
}
let compared = () => {
  let r = {a: num(), b: num()}
  ignore(r === r)
  num()
}
let pair = (r: record) => {
  ignore(({...r, b: num()}, num()))
  use(r)
}
