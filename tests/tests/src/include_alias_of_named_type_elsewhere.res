// The uses of `Include_alias_of_named_type` in another unit than `X`, with a
// named module type, one written in place, and none.

open Include_alias_of_named_type

module NameNamed = {
  include X.A
  module Sub = In.M
}

module OpenNamed = {
  include X.A
  open In.M
  let y = v
}

module IncludeNamed = {
  include X.A
  include In.M
}

module ArgumentNamed = {
  include X.A
  module R = Double(In.M)
}

module TypeOfNamed = {
  include X.A
  module Again: module type of In.M = In.M
}

module PackNamed = {
  include X.A
  let packed = module(In.M: V)
  module Again = unpack(packed)
}

module NameInline = {
  include X.Inline
  module Sub = In.M
}

module OpenInline = {
  include X.Inline
  open In.M
  let y = v
}

module IncludeInline = {
  include X.Inline
  include In.M
}

module ArgumentInline = {
  include X.Inline
  module R = Double(In.M)
}

module TypeOfInline = {
  include X.Inline
  module Again: module type of In.M = In.M
}

module PackInline = {
  include X.Inline
  let packed = module(In.M: V)
  module Again = unpack(packed)
}

module NamePlain = {
  include X.Plain
  module Sub = In.M
}

module OpenPlain = {
  include X.Plain
  open In.M
  let y = v
}

module IncludePlain = {
  include X.Plain
  include In.M
}

module ArgumentPlain = {
  include X.Plain
  module R = Double(In.M)
}

module TypeOfPlain = {
  include X.Plain
  module Again: module type of In.M = In.M
}

module PackPlain = {
  include X.Plain
  let packed = module(In.M: V)
  module Again = unpack(packed)
}

module Unpack = {
  include unpack(module(X.A: X.S))
  module Sub = In.M
}

module InFunctor = (P: X.S) => {
  include P
  module Sub = In.M
}

module Applied = InFunctor(X.A)

// A module type that includes `X.S` names `In.M` too.
module type InSignature = {
  include X.S
  module Sub: module type of In.M
}

module Signature: InSignature = {
  include X.A
  module Sub = In.M
}
