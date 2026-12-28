module type Abstract = {
  module type S
  type x
}
module A: Abstract = {
  module type S = {}
  type x = int
}
module AA = A
