// A polymorphic comparison exported through a signature is reported at the
// external, from the last item to the first and from the last field to the
// first.
module Both: {
  let equal: ('a, 'a) => bool
  let order: ('a, 'a) => int
} = {
  external equal: ('a, 'a) => bool = "%equal"
  external order: ('a, 'a) => int = "%compare"
}

module Specialized: {
  let equal: (int, int) => bool
} = {
  external equal: ('a, 'a) => bool = "%equal"
}

// The attribute of a module does not cover its coercion.
@warning("-102")
module Attribute: {
  let less: ('a, 'a) => bool
} = {
  external less: ('a, 'a) => bool = "%lessthan"
}

module type Compare = {
  type t
  let compare: (t, t) => int
}

module Functor = (Argument: Compare) => {
  let compare = Argument.compare
}

module Applied = Functor({
  type t = array<int>
  external compare: ('a, 'a) => int = "%compare"
})
