@val external log: 'a => unit = "console.log"
@val external eff: int => int = "Number"
let f = () => {
  let p = (Effects.fn, Int.fromString, eff(1))
  let (_, _, q) = p
  log(q)
  q
}
