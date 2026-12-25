- Map `await`, a failing `let`, a field of an or-pattern, a spread, `typeof` of a function and a function printed as the
  function it calls to their source, as well as an optional argument of an `@obj` external and an element read from an
  array literal, and stop mapping a value read from a module path.
- Write the `.map` file of `bsc -bs-source-map linked` and `hidden`.
- Do not map a function that is the argument of `Some` in a source map, as the OCaml compiler does.
