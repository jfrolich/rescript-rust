- Three trees T6, design turn 12: the two implementations of the lowering's interface find the same
  references (the variable an assignment writes, a global tested for null and undefined), a builder
  node without a row is asserted to be a leaf, the descent's stack is given room once a unit
  (`JsStmt::reserve_below`), and slice T6r-e (the function literals of a statement through the
  descent) is built once with its build prompt.
