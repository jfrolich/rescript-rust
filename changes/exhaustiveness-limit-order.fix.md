- A `switch` over a type with very many constructors reports a missing case as the previous compiler
  did: when the search for one is cut off after 1,000 questions, it is the first constructors that are
  left out, not the last.
