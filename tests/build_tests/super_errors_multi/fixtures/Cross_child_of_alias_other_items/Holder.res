module H = {
  module Sub = {
    type t = K3(string)
    let k = K3("a")

    module In = {
      let right = 1
    }
  }

  module type P = {
    module Mid = Sub
  }

  module O: P = {
    module Mid = Sub
  }
}

module Far: module type of H.O = H.O

module In = {
  let unrelated = "no"
}
