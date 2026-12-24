- Refuse an integer constant that does not fit OCaml's 63 bits, such as `4611686018427387905`, and one with a separator
  right after its radix prefix, such as `0x_10`.
