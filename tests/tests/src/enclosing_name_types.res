// A type of an alias whose target has the alias's own name, further out.
include Enclosing_name_types_lib
type nested = D.D.X.Al.u
let one: nested = 1
