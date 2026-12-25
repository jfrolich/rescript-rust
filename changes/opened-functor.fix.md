- Type checker: the result of a functor applied through an `open` names the functors of its own unit.
  With `open A` and `module M = F(X)`, where `F` applies the functor `G` of `A`, the types of `M`
  named a `G` that only `A` has: other units refused them, or took them for a type of another `G`.
