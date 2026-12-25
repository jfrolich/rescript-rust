// error-output-parity: accepted: the program's option abbreviates the predefined one
type option<'a> = option<'a>
type a = {x?: int}
let b = {x: 1}
let g = (r: a) => switch r { | {x: 1} => 1 | _ => 2 }
