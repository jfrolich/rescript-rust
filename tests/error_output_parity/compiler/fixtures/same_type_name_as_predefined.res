// error-output-parity: Typecore.Expr_type_clash, a type with the name of a predefined one
type array<'a> = Mine('a)
let y: array<int> = [1]
