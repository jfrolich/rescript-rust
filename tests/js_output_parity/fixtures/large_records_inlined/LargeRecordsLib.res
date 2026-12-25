@@config({flags: ["-bs-cross-module-opt"]})
// Functions that build a record with 20 or more labels, most of them left out,
// for LargeRecords.res to inline.
type t1 = {a: int, b: int, p0?: int, p1?: int, p2?: int, p3?: int, p4?: int, p5?: int, p6?: int, p7?: int, p8?: int, p9?: int, p10?: int, p11?: int, p12?: int, p13?: int, p14?: int, p15?: int, p16?: int, p17?: int, p18?: int, p19?: int}
type t2 = {a: int, b: int, q0?: int, q1?: int, q2?: int, q3?: int, q4?: int, q5?: int, q6?: int, q7?: int, q8?: int, q9?: int, q10?: int, q11?: int, q12?: int, q13?: int, q14?: int, q15?: int, q16?: int, q17?: int, q18?: int, q19?: int}
@inline let mk1 = (x): t1 => {a: x, b: 1}
@inline let mk2 = (x): t2 => {a: x, b: 1}
@inline let const1 = (): t1 => {a: 7, b: 1}
@inline let const2 = (): t2 => {a: 7, b: 1}
