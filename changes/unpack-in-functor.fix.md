- Type checker: a functor can `unpack` a module whose module type is named through another module (`A.V`), when that
  module type declares no type of its own. It was refused with "This expression creates fresh types".
