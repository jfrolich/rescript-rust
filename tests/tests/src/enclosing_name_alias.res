module Other = {
  let v = "wrong"
  let l = "wrong"
}
module Z = Enclosing_name_lib.W.X
module Made = Enclosing_name_modtype_lib.W.Make({
  let p = 7
})
module Held: Enclosing_name_modtype_lib.W.Holder = {
  let x = Enclosing_name_modtype_lib.T(1)
  module Held = Enclosing_name_modtype_lib.Al
}
module Pair: Enclosing_name_modtype_lib.W.X.Pair = {
  let x = Enclosing_name_modtype_lib.T(1)
  let w = Enclosing_name_modtype_lib.W.Q(2)
  module Held = Enclosing_name_modtype_lib.Al
}
