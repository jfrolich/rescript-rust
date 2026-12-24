// A conditional whose branches are both `()` in return position ends in a
// `return` wherever something follows it in the function.
@val external use: 'a => unit = "use"
@val external cond: unit => bool = "cond"
@val external num: unit => int = "num"
type v = A(int) | B(int) | C(int) | D(int) | K | L
type p = [#a | #b | #c | #x(int) | #y(int)]
@unboxed type u = S(string) | N(float) | T(bool) | O({x: int})

let blocks = v =>
  switch v {
  | A(_) => if cond() { () } else { () }
  | B(x) => use(x)
  | C(x) => use(x + 1)
  | D(_) => use(9)
  | K | L => use(10)
  }

let constants = v =>
  switch v {
  | K => if cond() { () } else { () }
  | L => use(1)
  | A(_) | B(_) => use(2)
  | _ => if cond() { () } else { () }
  }

let integers = n =>
  switch n {
  | 0 => if cond() { () } else { () }
  | 1 => use(1)
  | 2 => if n > num() { () } else { () }
  | 3 => use(3)
  | _ => use(4)
  }

let strings = s =>
  switch s {
  | "a" => if cond() { () } else { () }
  | "b" => use(1)
  | "c" => use(2)
  | _ => if cond() { () } else { () }
  }

let polymorphic = (p: p) =>
  switch p {
  | #a => if cond() { () } else { () }
  | #b => use(1)
  | #c => use(2)
  | #x(_) => if cond() { () } else { () }
  | #y(n) => use(n)
  }

let untagged = u =>
  switch u {
  | S(_) => if cond() { () } else { () }
  | N(n) => use(n)
  | T(b) => use(b)
  | O({x}) => use(x)
  }

let nested = (v, w) =>
  switch v {
  | A(_) =>
    switch w {
    | A(_) => if cond() { () } else { () }
    | B(x) => use(x)
    | C(x) => use(x + 1)
    | _ => if cond() { () } else { () }
    }
  | B(_) => if cond() { if cond() { () } else { () } } else { () }
  | C(x) => use(x)
  | _ => use(0)
  }

let afterLet = v =>
  switch v {
  | A(x) => {
      let y = num()
      use(y)
      if y > x { () } else { () }
    }
  | B(_) => {
      let _ = num()
      if cond() { ignore(1) } else { ignore(2) }
    }
  | C(x) => use(x)
  | _ => use(0)
  }

let pureTest = (v, b) =>
  switch v {
  | A(_) => if b { () } else { () }
  | B(x) => use(x)
  | C(_) => if b { () } else { () }
  | _ => use(0)
  }

let branch = (v, b) => {
  if b {
    if cond() { () } else { () }
  } else {
    switch v {
    | A(_) => if cond() { () } else { () }
    | B(x) => use(x)
    | C(x) => use(x + 2)
    | _ => ()
    }
  }
}

let followed = v => {
  if cond() { () } else { () }
  switch v {
  | A(_) => if cond() { () } else { () }
  | B(x) => use(x)
  | C(x) => use(x + 2)
  | _ => ()
  }
  use(1)
}

let rec loop = (v, n) =>
  switch v {
  | A(_) => if cond() { () } else { () }
  | B(_) => loop(v, n - 1)
  | C(x) => use(x)
  | _ => if n > 0 { loop(A(1), n - 1) } else if cond() { () } else { () }
  }

let handlers = v =>
  switch v {
  | A(_) => try { if cond() { () } else { () } } catch { | _ => use(1) }
  | B(_) => try use(1) catch { | Not_found => if cond() { () } else { () } | _ => use(2) }
  | C(_) => try use(1) catch { | _ => if cond() { () } else { () } }
  | _ => use(3)
  }

// The two groups share an action through a static catch.
let shared = (v, w) =>
  switch (v, w) {
  | (A(1), _) | (_, B(2)) => if cond() { () } else { () }
  | (B(x), _) => use(x)
  | (C(x), A(_)) => use(x + 1)
  | (_, C(_)) => if cond() { () } else { () }
  | _ => use(7)
  }

let last = () => if cond() { () } else { () }
let lastPure = b => if b { () } else { () }
