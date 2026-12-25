// The arities other modules read are those of three rounds of collection. The
// result of `f1` is known only to a fourth.
@val external ext: 'a => unit = "ext"
let rec f0 = (x: int) => { ext(x); ext(x); ext(1); f1(x) }
and f1 = (x: int) => { ext(x); ext(x); ext(2); f2(x) }
and f2 = (x: int) => { ext(x); ext(x); ext(3); f3(x) }
and f3 = (x: int) => { ext(x); ext(x); ext(4); f4(x) }
and f4 = (x: int) => { ext(x); ext(x); ext(5); (y: int) => { ext(y); ext(x); ext(f0) } }
module Sub = { let go = (a: int, b: int) => { ext(a); ext(b); ext(a); ext(b); ext(1) }
 let make = (a: int) => { ext(a); ext(a); ext(a); ext(2); ext(a) }
 module Deep = { let make = (a: int) => { ext(a); ext(a); ext(a); ext(3); ext(a) } } }
module F = (P: {let id: int => int}) => { let r = x => P.id(x); let s = (x, y) => P.id(x + y) }
