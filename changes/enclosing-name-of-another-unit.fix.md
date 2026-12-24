- Type checker: a module alias, type, module type or exception in a nested
  module that names an item two or more modules further out
  (`module W = { module X = { module Al = Al } }`) is that item wherever the
  nested module is included, opened or aliased, in its own file and in
  another. It was looked up among the items of the file that uses it, which
  gave the value of another module without an error, refused a valid program,
  or overflowed the stack.
- Type checker: `module type of A.W` for a nested module of another file is
  the module's own signature, so a module with types of its own can have it.
- Type checker: `open A` followed by `include Other` or `F(Other)`, where
  `Other` is an alias in `A` of another module of `A`, uses that module. It
  read an undefined or unrelated variable.
- Type checker: a module of `B` that is an alias in `B` is found when the file
  also has an alias of `B` itself (`module Q = B`).
