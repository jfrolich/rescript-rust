// The argument has no name, so the type of `r` is written without it.
module F = (P: {module I: {type s = int}}) => {
  let r: array<option<P.I.s>> = [None]
}
module X = {module I = {type s = int}}
module M = F({include X})
let bad: string = M.r
