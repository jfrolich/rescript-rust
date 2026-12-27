- Error messages: a type inside a type of an aliased module is written with the path the program used (`S.t`), not with the
  path of the module the alias stands for.
  This also holds for an alias of an alias in the same file. When the alias has ended with its block, the path is that of the
  module itself, and what a module inside the aliased one names from around itself keeps the name it has there.
