// error-output-parity: Typecore.Name_type_mismatch, reported before the value is typed
type option<'a> = Mine('a)
type a = {x?: int}
let b = {x: unknown}
