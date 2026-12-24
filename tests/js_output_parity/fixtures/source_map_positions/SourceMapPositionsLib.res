@@config({flags: ["-bs-cross-module-opt"]})

// Inlined by SourceMapPositions.res.


let minus = (a: int, b: int) => b - a
let minusLast = (_x: int, a: int, b: int) => b - a
let adderLast = (_x: int, a: int) => (b: int) => b - a
let adder = (a: int) => (b: int) => b - a
