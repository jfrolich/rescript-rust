// error-output-parity: attributes and type of an external are mapped before its declaration is typed
@foo({let g = () => await 1
g}) @val external f: int => int = "f"
