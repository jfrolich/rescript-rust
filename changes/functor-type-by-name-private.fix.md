- Type checker: a functor whose type is a name, `module S: T` with
  `module type T = (P: {type t}) => {type t = private int}`, has the types its
  functor type says: `S(X).t` is `private int`. A module type that declares such
  a functor was refused with "Signature mismatch", and `(x :> int)` with "is not
  a subtype".
