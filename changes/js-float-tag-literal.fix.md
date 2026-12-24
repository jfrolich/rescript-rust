- Print the number of a float in `@as` on a constructor, `@as(0x1.8) A(int)` or
  `@as(1_000.5)`, as the OCaml compiler does. A hexadecimal one was printed as
  written, in the constructor's tag and in a `switch`, which is not JavaScript.
- Print a number for a float with zeros in front of an exponent, after a minus or
  around a separator: `0e1`, `-007.5` and `0_00.5` are `0e1`, `-7.5` and `0.5`,
  no longer `e1`, `-007.5` and `00.5`, which are not numbers in JavaScript.
