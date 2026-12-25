module Sub = {
  type e = Red | Green(string)
  type a<'p> = array<'p>
  type k = K(a<e>)
  module W = {
    module In = {
      type e = Red | Green(string)
      type a<'p> = array<'p>
      type k = K(a<e>)
      let v: k = K([Green("x")])
    }
  }
  module Al = W.In
}
