// In return position `&&` and `||` are conditionals that `Lambda.if_` simplifies.
@val external g: int => bool = "g"
external bool: 'a => bool = "%identity"

let andTrue = (b, x) => (g(x) && b) && true
let orFalse = (b, x) => g(x) && b || false
let orAndTrue = (b, x) => (b || g(x)) && true
let nested = (b, x) => (((g(x) || b) && true) || false) && true
let notOrFalse = (b, x) => !b || g(x) || false
let compared = (x: int, y) => (x < y && true) || false
let kept = x => g(x) && true
let keptOr = x => g(x) || false
let andFalse = (b, x) => (b || g(x)) && false
let orTrue = (b, x) => g(x) && b || true
let left = (b, x) => true && (b || g(x))
let leftOr = (b, x) => false || (b && g(x))
let skipped = x => (true || false) || g(x)
let skippedAnd = x => (true && false) && g(x)
let zero = x => bool(0) && g(x)
let text = x => bool("a") && g(x)
let null = x => bool(Nullable.null) || g(x)
let value = (b, x) => {
  let v = (g(x) && b) && true
  (v, x)
}

// The operand that is left is in tail position.
let rec loop = (b, x) => (b || loop(g(x), x + 1)) && true
let rec loopOr = (b, x) => (b && loopOr(g(x), x + 1)) || false
let rec noLoop = (b, x) => loop(b, x) && noLoop(b, x + 1) && b
let rec noCall = (b, x) => (true || false) || noCall(b, x + 1)

let branches = (b, x) =>
  switch x {
  | 0 => (b || g(x)) && true
  | 1 => (g(x) && b) || false
  | _ => try (b || g(x)) && true catch {
    | _ => (b && g(x)) || false
    }
  }
