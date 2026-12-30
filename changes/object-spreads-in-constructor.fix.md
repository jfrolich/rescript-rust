- Several object types spread between the braces of a constructor are one object, as they
  are for an exception, and a spread among them that is neither an object nor a record is
  refused: `type t = A({...o, ...n})` with `type n = int` was accepted.
