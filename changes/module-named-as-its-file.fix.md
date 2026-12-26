- Type checker: a module that has the name of its file (`module A = Base` in `A.res`) can be reached through another
  alias of it (`module B = A`, then `module C = A.B` in another file).
