- Type checker: a functor can `unpack` a module whose module type is named through another module (`A.V`), when that
  module type declares no type of its own. An expression in a functor, and a generative functor (`() => {...}`) in it,
  can `unpack` any module and apply a generative functor, and so can the module of a `module type of`. These were
  refused with "This expression creates fresh types".
