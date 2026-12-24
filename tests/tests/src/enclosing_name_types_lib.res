module D = {
  module S = { module Y = { type u = int } }
  module D = {
    module X = {
      module S = S.Y
      module Al = S
    }
  }
}
