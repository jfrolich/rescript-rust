// An anonymous functor argument makes the result's types non-dependent; the copy keeps a resolved conjunctive field as the row held it.
module F = (X: {}) => {
  let g = x => {
    let _ = switch x {
    | #a => 1
    }
    let _ = [x, #a]
    x
  }
}
module N = F({})
let h = x => (N.g(x) :> string)
