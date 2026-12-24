// error-output-parity: the warning scope of an external holds for its redundant @string
@warning("-103") @val external f: @string [#a | #b] => unit = "f"
let z: int = "a"
