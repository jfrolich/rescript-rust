// error-output-parity: Typecore.Pattern_type_clash, option as another type's abbreviation
type option<'a> = array<'a>
type a = {x?: int}
let g = (r: a) => switch r { | {x} => x }
