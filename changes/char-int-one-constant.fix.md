- Match `'a'` and `97` as one constant when a `switch` names both, also inside
  tuples, records, constructors and arrays. Such a `switch` could take the wrong
  case or stop the compiler.
- Compare float literals of a `switch` by their value when they are written with
  `_` or in hexadecimal. `1_000.` and `2_000.` counted as the same case.
