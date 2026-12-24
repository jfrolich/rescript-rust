// error-output-parity: a type error before a refused external comes first
let z: int = "a"
@val external f: (@as(1.5) _, int) => int = "f"
