- Type checker: a package over a module type defined in a block no longer leaves
  that block. It is refused with "it would escape the scope of its equation";
  before, two calls of one function could exchange values of different types.
  A package over the block's own name for an outer module type is accepted.
