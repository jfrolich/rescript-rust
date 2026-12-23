- Print the number of a float in `@as` on a constructor, `@as(0x1.8) A(int)` or
  `@as(1_000.5)`, as the OCaml compiler does. A hexadecimal one was printed as
  written, in the constructor's tag and in a `switch`, which is not JavaScript.
