- JavaScript output: an export has the value of its own binding. When another
  binding of the unit had the same name and the same initialiser, as in
  `module M = {let k = r.k}`, `r.k = 5`, `let k = r.k`, the module exported the
  other one, whose value may be of an earlier time.
