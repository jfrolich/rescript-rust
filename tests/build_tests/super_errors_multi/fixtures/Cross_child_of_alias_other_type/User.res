type t = Holder.Far.Mid.t
module Al = Holder.Far.Mid
module type T = module type of Al

module F = (P: T) => {
  let s: string = P.In.right
}
