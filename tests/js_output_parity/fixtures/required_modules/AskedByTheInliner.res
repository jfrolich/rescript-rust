// Only the inliner asks here, and also when it may not inline: the arity of
// the function is that of its last expression.
@val external log: 'a => unit = "console.log"
let load = () => import(Effects.other)
%%private(
  let call = () => {
    ignore(Effects.fn(1))
    2
  }
)
log("done")
