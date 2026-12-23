- A local function called once in tail position is inlined as the OCaml
  compiler does in three more cases: no unused copy of it is left in a function
  literal in the condition of an `if` or a `while`, in the bounds of a range
  loop or in the iterable of a `for...of`; the parameter of a loop whose self
  call sits in a branch the compiler folded away keeps its `_n` copy; and the
  source map keeps the positions of the cases of a string `switch`.
