// error-output-parity: Typecore.Name_type_mismatch, a variable for such a field
type option<'a> = Mine('a)
type a = {x?: int}
let g = ({x}: a) => x
