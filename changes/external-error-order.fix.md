- Report an invalid external, such as one with `@as(1.5)`, when its declaration is typed: in source order, an
  implementation before its signature, and after an earlier type error.
- With `-bs-no-builtin-ppx`, compile an external in a nested module, module type or functor. A use of it stopped the
  compiler with an internal error.
- Report a malformed `@warning` and a `@ppwarning` on an external or a value of a signature, and refuse an OCaml spelling
  such as `@ocaml.deprecated` on an external.
- Print the type checker's warnings when a warning about an unused attribute is an error.
