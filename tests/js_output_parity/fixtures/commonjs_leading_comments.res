// Comments that lead the file stand before the CommonJS 'use strict'
// (compiler/core/js_dump_program.ml:139-143), after configured directives.
@@directive("'use client'")

%%raw("/* lead one */")
%%raw(`/**
 * lead two, of several lines
 */`)
%%raw("// lead three")

@module("m") external m: int => int = "m"

let one = m(1)
let default = m(2)
