- Refuse a type argument that breaks the constraint of its parameter when the
  constraint names an abbreviation, as in `t2<int>` for
  `type t2<'p> = array<'p> constraint 'p = t0` and `type t0 = bool` declared
  together. Such a program compiled, and could use a value at the wrong type.
