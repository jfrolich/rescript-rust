- New type checker (not used by default): a call of an external that a later value hides has its
  mapping in the source map again.
  This holds for an external of a relative path (`@module("./m")`) too: five programs of the test
  `an_expression_compiles_as_todays` differed there, in the source map alone.
