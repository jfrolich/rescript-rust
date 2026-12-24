// error-output-parity: a type error before an external with a redundant @string comes first
let z: int = "a"
@val external f: @string [#a | #b] => unit = "f"
