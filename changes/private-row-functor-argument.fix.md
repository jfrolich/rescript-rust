- Type checker: a functor that uses an open private polymorphic variant (`private [> #a]`) of its argument can be applied
  to a structure written in place when the signature around it hides the type. When it is not hidden the application is
  refused, as by the OCaml compiler; some of these programs were accepted.
