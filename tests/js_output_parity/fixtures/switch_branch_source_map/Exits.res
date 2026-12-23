// Static catches whose handlers are dispatched together by `switch (exit)`: the
// dispatch is a switch of its own, whose clauses follow the same rule.
open Shapes

type rec term = Val(int) | Neg(term) | Sum(int) | Pow(int, int) | Frac(int, int) | Gcd(int, int)

let return = (a, b) =>
  switch (a, b) {
  | (Neg(x), y) | (x, Neg(y)) => use(x); use(y); num(1)
  | (Val(_), Val(_)) => 111
  | (Gcd(n, d), Gcd(m, e)) | (Frac(n, d), Frac(m, e)) => use(n + m); num(d + e)
  | (Sum(_), y) if num(y) > 1 => use(3); num(3)
  | (x, Sum(_)) if num(x) > 1 => use(4); num(4)
  | (Pow(_), _) => use(5); num(5)
  | (_, Pow(_)) => use(6); num(6)
  | (Sum(_), _) => use(5); num(5)
  | (_, Sum(_)) => use(6); num(6)
  | (Gcd(_), _) => use(7); num(7)
  | (_, Gcd(_)) => use(8); num(8)
  | _ => use(9); num(9)
  }

let binding = (a, b) => {
  let r = switch (a, b) {
  | (Neg(x), y) | (x, Neg(y)) => use(x); use(y); num(1)
  | (Val(_), Val(_)) => 111
  | (Gcd(n, d), Gcd(m, e)) | (Frac(n, d), Frac(m, e)) => use(n + m); num(d + e)
  | (Sum(_), y) if num(y) > 1 => use(3); num(3)
  | (x, Sum(_)) if num(x) > 1 => use(4); num(4)
  | (Pow(_), _) => use(5); num(5)
  | (_, Pow(_)) => use(6); num(6)
  | (Sum(_), _) => use(5); num(5)
  | (_, Sum(_)) => use(6); num(6)
  | (Gcd(_), _) => use(7); num(7)
  | (_, Gcd(_)) => use(8); num(8)
  | _ => use(9); num(9)
  }
  use(r)
  use(r)
  num(r)
}

let value = (a, b) => num(num(0) + switch (a, b) {
  | (Neg(x), y) | (x, Neg(y)) => use(x); use(y); num(1)
  | (Val(_), Val(_)) => 111
  | (Gcd(n, d), Gcd(m, e)) | (Frac(n, d), Frac(m, e)) => use(n + m); num(d + e)
  | (Sum(_), y) if num(y) > 1 => use(3); num(3)
  | (x, Sum(_)) if num(x) > 1 => use(4); num(4)
  | (Pow(_), _) => use(5); num(5)
  | (_, Pow(_)) => use(6); num(6)
  | (Sum(_), _) => use(5); num(5)
  | (_, Sum(_)) => use(6); num(6)
  | (Gcd(_), _) => use(7); num(7)
  | (_, Gcd(_)) => use(8); num(8)
  | _ => use(9); num(9)
  })

let effect = (a, b) => {
  ignore(switch (a, b) {
  | (Neg(x), y) | (x, Neg(y)) => use(x); use(y); num(1)
  | (Val(_), Val(_)) => 111
  | (Gcd(n, d), Gcd(m, e)) | (Frac(n, d), Frac(m, e)) => use(n + m); num(d + e)
  | (Sum(_), y) if num(y) > 1 => use(3); num(3)
  | (x, Sum(_)) if num(x) > 1 => use(4); num(4)
  | (Pow(_), _) => use(5); num(5)
  | (_, Pow(_)) => use(6); num(6)
  | (Sum(_), _) => use(5); num(5)
  | (_, Sum(_)) => use(6); num(6)
  | (Gcd(_), _) => use(7); num(7)
  | (_, Gcd(_)) => use(8); num(8)
  | _ => use(9); num(9)
  })
  use(0)
}

let rec loop = (a, b) =>
  switch (a, b) {
  | (Neg(x), y) | (x, Neg(y)) => use(x); use(y); loop(x, y)
  | (Val(_), Val(_)) => 111
  | (Gcd(n, d), Gcd(m, e)) | (Frac(n, d), Frac(m, e)) => use(n + m); num(d + e)
  | (Sum(_), y) if num(y) > 1 => use(3); num(3)
  | (x, Sum(_)) if num(x) > 1 => use(4); num(4)
  | (Pow(_), _) => use(5); num(5)
  | (_, Pow(_)) => use(6); loop(b, a)
  | (Sum(_), _) => use(5); num(5)
  | (_, Sum(_)) => use(6); loop(b, a)
  | (Gcd(_), _) => use(7); num(7)
  | (_, Gcd(_)) => use(8); num(8)
  | _ => use(9); num(9)
  }
