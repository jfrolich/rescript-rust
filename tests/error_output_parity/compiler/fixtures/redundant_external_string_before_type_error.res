// error-output-parity: the redundant @string of an external warns before the type error after it
@val external f: @string [#a | #b] => unit = "f"
let z: int = "a"
