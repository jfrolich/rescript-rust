type t = Holder.Far.Mid.t
module Al = Holder.Far.Mid
module type T = module type of Al

module Z: T = {
  type t = Al.t = K3(string)
  let k = Al.k

  module In = {
    let unrelated = "x"
  }
}
