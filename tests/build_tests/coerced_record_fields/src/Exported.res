// Records and variants that `Main` reads through a type with the fields in
// another order.
@val external log: 'a => unit = "log"
let one = (x: int) => { log(x); log(x); log(x); log(x); log(1); x }
let two = (x: int, y: int) => { log(x); log(y); log(x); log(y); log(2); x + y }
type small = {f: int => int, g: (int, int) => int, a: int}
type smallTurned = {g: (int, int) => int, a: int, f: int => int}
let small: small = {f: one, g: two, a: 1}
type large = {o?: int, f: int => int, p?: int, g: (int, int) => int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
type largeTurned = {g: (int, int) => int, p?: int, f: int => int, o?: int, n0?: int, n1?: int, n2?: int, n3?: int, n4?: int, n5?: int, n6?: int, n7?: int, n8?: int, n9?: int, n10?: int, n11?: int, n12?: int, n13?: int, n14?: int, n15?: int, n16?: int, n17?: int}
let large: large = {f: one, g: two}
type variant = A({a: int, b: int}) | B({b: int, a: int}) | C(int)
type variantTurned = C(int) | B({a: int, b: int}) | A({b: int, a: int})
let variant = A({a: 10, b: 20})
let readB = (v: variantTurned) => switch v { | A({b}) => b | B({b}) => b | C(n) => n }
