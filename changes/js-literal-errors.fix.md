- Refuse an integer constant that does not fit OCaml's 63 bits, such as `4611686018427387905`, one with a separator
  right after its radix prefix, such as `0x_10`, and, with `-bs-no-builtin-ppx`, one with the suffix `l`.
- Print the polymorphic variant `#08` as `"08"` and `#"+5"` as `"+5"`, not as `8` and `5`.
