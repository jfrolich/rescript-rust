// error-output-parity: Typecore.Expr_type_clash, an abstract type called option
type option<'a>
type a = {x?: int}
let b = {x: 1}
