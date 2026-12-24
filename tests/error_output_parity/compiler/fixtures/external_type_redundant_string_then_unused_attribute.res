// error-output-parity: warnings 103 and 101 of one external, both in its type
@val external f: (@string [#a | #b], @as("x") int) => int = "f"
