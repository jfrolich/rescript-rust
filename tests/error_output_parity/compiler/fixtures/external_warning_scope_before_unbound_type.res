// error-output-parity: the scope of an external is entered before an unbound type
@warning(1) @ppwarning("hi") @val external f: missing => int = "f"
