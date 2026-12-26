let f = async (p: promise<{"a": int}>) => (await p)["b"] + 1
