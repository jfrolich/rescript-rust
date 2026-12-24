- Accept `@as(0x10)`, `@as(1_000)` and other spellings of an integer on an external's argument and in an `@int`
  polymorphic variant. The compiler stopped with `Failure("int_of_string")`, and genType counted such a label from 0.
- Refuse a separator right after a radix prefix, `@as(0x_10)`, on a constructor.
