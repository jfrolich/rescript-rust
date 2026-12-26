@@config({flags: ["-bs-cross-module-opt"]})

// Inlined by SourceMapPositions.res.


let minus = (a: int, b: int) => b - a
let minusLast = (_x: int, a: int, b: int) => b - a
let adderLast = (_x: int, a: int) => (b: int) => b - a
let adder = (a: int) => (b: int) => b - a

// Exported by SourceMapPositions.res through a signature: its position is in this file.
let beforeExternal = "é"; external exported: int => int = "exported"

// Read by name.
let held = {contents: 1}
let second = (_, b) => b
