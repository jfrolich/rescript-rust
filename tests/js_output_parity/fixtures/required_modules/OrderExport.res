// The coercion of the exports asks for the arity of a constant.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
module F = (M: {let k: bool}) => {
  let z = M.k
}
include F(Effects)
log("done")
