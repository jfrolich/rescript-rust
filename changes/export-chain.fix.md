- JavaScript output: an export is the variable it names. It was followed
  through aliases of the same name to the first one, also through a variable
  that is assigned: `let n = seed`, `let n = {let n = ref(n); n := 2; n.contents}`
  exported `seed`.
- JavaScript output: a module exports all its names when a statement at its top
  level throws, as in `let a = 1`, `throw(Not_found)`, `let b = 2`. All exports
  were missing.
