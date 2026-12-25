module F = (P: {}) => {
  module In = Alias_target
}
module Al = F({})
module M = Al.In
