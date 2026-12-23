- Reading a field that a record rest removed (`let {a: _, ...rest as rest} = s`,
  then `s.a`) prints as the OCaml compiler prints it. Binding two such reads, or
  binding one after another read, no longer prints a variable that is declared
  nowhere; reads inside functions, conditionals, loops and `switch` use the
  variable of the pattern; and a field with a reserved name keeps its name.
  A pattern of which only a removed field is used stays.
