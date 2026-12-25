- Refuse a `unit` argument of a `@set`, `@get_index` or `@set_index` external also after arguments that are constants, as the OCaml compiler
  does. `@set external f: (@as("k") _, unit) => int = "x"` is refused now. Give the external the arguments the
  access needs, the object and, for `@set` and `@set_index`, the value, each as a constant or with a type other
  than `unit`; when all are constants, a call of it takes `()` without a `unit` in the type.
