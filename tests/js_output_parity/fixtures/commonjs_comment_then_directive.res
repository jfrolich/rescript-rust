// A raw directive is a statement, not a comment: it stays below the imports, and
// with it a comment that follows it.
%%raw("/* lead */")
%%raw("'use asm'")
%%raw("/* not lead */")

@module("m") external m: int => int = "m"

let one = m(1)
