- Error messages: a type inside a type of an aliased module is written with the path the program used (`S.t`), not with the
  path of the module the alias stands for.
  A type that a module inside the aliased one names from around itself keeps the name it has there: after
  `module T = Sv.T`, `T.Add.make()` is a `Sv.T.t`.
