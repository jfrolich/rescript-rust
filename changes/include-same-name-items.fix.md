- Type checker: `include` and `module type of` keep a type, a module type and a module of one name apart,
  also when the module holds a module of its own name. A functor whose parameter's module type `T` stands
  beside a module `T` is no longer refused, and neither is a module checked against its own module type when
  it applies a functor to one of its items.
