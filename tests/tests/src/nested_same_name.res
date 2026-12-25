// Three modules `Al`, one in another. The sealed type of the innermost names
// `X` of the outermost, which no alias of the innermost may take over.
module Al = {
  module Sub = {
    module X = {
      type t = K4(string)
      let k = K4("outer")
      let show = (K4(s)) => s
    }
    module Deep = {
      module Al = {
        module type S = {
          type t
          let k: t
          let show: t => string
        }
        module Al: S with type t = X.t = X
        module Sub = Al
      }
      module F = (P: {let p: string}) => {
        let show = Al.Sub.show
        let v = P.p ++ show(Al.Sub.k)
      }
    }
  }
}
module A = Al.Sub.Deep.F({let p = "p "})
let same = A.show(Al.Sub.X.k)
