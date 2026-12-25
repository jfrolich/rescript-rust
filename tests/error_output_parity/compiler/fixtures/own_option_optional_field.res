// error-output-parity: Typecore.Name_type_mismatch, an optional field whose option is the program's
type option<'a> = Mine('a)
type a = {x?: int}
let b = {x: 1}
