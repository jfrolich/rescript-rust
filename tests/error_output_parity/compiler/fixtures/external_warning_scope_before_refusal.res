// error-output-parity: the scope of a refused external is entered before its error
@warning(1) @ppwarning("hi") @val external f: (@as(1.5) _, int) => int = "f"
