// The generated lines of the inline source map count the comments and the
// directive in the order they are printed.
%%raw("/* lead one */")
%%raw("// lead two")

@module("m") external m: int => int = "m"

let one = m(1)
let two = x => m(x) + one
