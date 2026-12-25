// The same with a function that is inlined itself: nothing of `Effects` is left
// in the call, and its import stays static because the lowering asked.
let run = x => {
  let y = Through.small(x)
  ignore(import(Effects.other))
  y
}
