// `module type of Sub` binds the modules of `Sub` again: `W` is `Sub.W` in the
// constraint of `Z`, `Q.W` in the type `T`, and `Other.W` in `Other`, whose
// values are others. The constrained `Empty` makes the compiler compare the
// unit with its whole inferred signature.
module type Empty = {}
module Empty: Empty = {}

module Sub = {
  module W = {
    module In = {
      type t = K(string)
      let k = K("of Sub")
      let show = (K(name)) => "Sub shows " ++ name
    }
  }
  module Sub = {
    include W
  }
}

module type T = {module Q: module type of Sub}
module Z: T with module Q = Sub = {
  module Q = Sub
}

module Other: module type of Sub = {
  module W = {
    module In = {
      type t = Sub.W.In.t = K(string)
      let k = K("of Other")
      let show = (K(name)) => "Other shows " ++ name
    }
  }
  module Sub = {
    module In = W.In
  }
}

module Read = (X: T) => {
  let nested = X.Q.Sub.In.show(X.Q.Sub.In.k)
  let direct = X.Q.W.In.show(X.Q.W.In.k)
}
module ReadSub = Read(Z)
module ReadOther = Read({
  module Q = Other
})

let opened = {
  open Other
  W.In.show(Sub.In.k)
}
let unopened = {
  open Sub
  W.In.show(Sub.In.k)
}
