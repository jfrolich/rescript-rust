- Report an invalid external, such as one with `@as(1.5)`, when its declaration is typed: in source order, an
  implementation before its signature, and after an earlier type error.
- With `-bs-no-builtin-ppx`, compile an external in a nested module, module type or functor. A use of it stopped the
  compiler with an internal error.
