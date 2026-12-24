// error-output-parity: a fatal warning in an expression, then the warnings of the type checker
let z = @as("x") 1
@val external f: @string [#a | #b] => unit = "f"
