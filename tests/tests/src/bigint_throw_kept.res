// `**`, `/` and `%` throw on some bigints, so they stay when their value is
// not needed, unless the right operand is a literal that cannot throw.
@val external log: 'a => unit = "console.log"

let test = (x: bigint, y: bigint) => if x ** y == 1n { () }
let head = (x: bigint, y: bigint) => {
  if x ** y == 1n { () } else { () }
  log(1)
}
let equalBranches = (x: bigint, y: bigint) => x ** y == 1n ? true : true
let conjunction = (x: bigint, y: bigint, c: bool) => (c && x ** y == 1n) && false
let disjunction = (x: bigint, y: bigint, c: bool) => (c || x ** y == 1n) || true
let twice = (x: bigint, y: bigint, z: bigint) => x ** y == z && x ** y == z
let length = (x: bigint, y: bigint) => [x ** y]->Array.length
let some = (x: bigint, y: bigint) => Some(x ** y) == None
let zero = (x: int, y: bigint) => 0 * (x + (y ** y == 1n ? 1 : 2))

let divided = (x: bigint, y: bigint) => [x / y]->Array.length
let remainder = (x: bigint, y: bigint) => [mod(x, y)]->Array.length
let divideTwice = (x: bigint, y: bigint, z: bigint) => x / y == z && x / y == z

let safePower = (x: bigint) => [x ** 2n]->Array.length
let throwingPower = (x: bigint) => [x ** -2n]->Array.length
let safeQuotient = (x: bigint) => [x / 2n]->Array.length
let throwingQuotient = (x: bigint) => [x / 0n]->Array.length

let intQuotient = (x: int, y: int) => [x / y]->Array.length
let intRemainder = (x: int, y: int) => [mod(x, y)]->Array.length
let intSafe = (x: int) => [x / 3, mod(x, 3)]->Array.length
let floatQuotient = (x: float, y: float) => [x / y]->Array.length
let floatPower = (x: float, y: float) => x ** y == 1. && x ** y == 1.

// An argument that may throw is evaluated before the statements of a later one.
let beforeTry = (a: bigint, b: bigint, x) => (a ** b, try { log(x); 1 } catch { | _ => 2 })
let beforeLoop = (a: bigint, b: bigint, x) => (
  a ** b,
  {
    let r = ref(0)
    while r.contents < x {
      r := r.contents + 1
    }
    r.contents
  },
)
let beforeSwitch = (a: bigint, x) => (a ** -1n, switch x { | 1 => log(x); 1 | _ => 2 })
let safeBeforeTry = (a: bigint, x) => (a ** 2n, try { log(x); 1 } catch { | _ => 2 })
let floatBeforeTry = (a: float, b: float, x) => (a / b, try { log(x); 1 } catch { | _ => 2 })
