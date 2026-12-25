// error-output-parity: the warning of an argument read before the refused one comes first
@val external f: (@as(1.5) _, @string [#a | #b]) => unit = "f"
