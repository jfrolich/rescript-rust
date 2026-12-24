// The order of the rules of a conditional, a static catch in a `try` of a
// loop, and the place of the variable a pattern binds before a guard.
@val external use: 'a => unit = "use"
@val external ext: ('a, 'b) => int = "ext"
@val external cond: unit => bool = "cond"
@val external num: unit => int = "num"
@val external asInt: int => int = "same"
@val external asUnit: int => unit = "same"
type v = A(int) | B(int) | C(int) | D(int)

// Equal branches are compared after the branches of `!c` are swapped.
let negatedUnits = v =>
  switch v {
  | A(_) => if !cond() { () } else { () }
  | B(_) => if !cond() { use(1) } else { use(1) }
  | C(_) => if !cond() { if num() == 1 { () } else { () } } else { () }
  | D(_) => if cond() { () } else if !cond() { () } else { () }
  }
let negatedValues = () => (
  if !cond() { 1 } else { 1 },
  if !cond() { 0 } else { 0 },
  if !cond() { ext(1, 2) } else { ext(1, 2) },
  if !cond() { None } else { None },
  if !cond() { false } else { false },
  if !cond() { true } else { false },
  if !cond() { false } else { true },
)
let nestedBranches = b => (
  if !cond() { if b { 1 } else { 2 } } else { 2 },
  if !cond() { 1 } else if b { 1 } else { 2 },
  if !cond() { if cond() { 1 } else { 1 } } else { 1 },
  if b { if !cond() { 1 } else { 1 } } else { 1 },
)
let negatedEffects = () => {
  if !cond() { use(1) } else { use(1) }
  if !cond() { use(1) } else { use(2) }
  if !cond() { ignore(ext(1, 2)) } else { ignore(ext(1, 2)) }
  use(3)
}

// The body of a `try` is inside a `try`, also when the function is a loop.
let rec tryInALoop = (n, b) =>
  switch n {
  | 0 => use(0)
  | 1 =>
    try switch n {
    | 1 => use(1)
    | 2 if b => use(2)
    | _ => ()
    } catch {
    | _ => tryInALoop(n - 1, b)
    }
  | _ => tryInALoop(n - 1, !b)
  }
let rec tryPairInALoop = (v, w, n) =>
  if n == 0 {
    ()
  } else if n == 1 {
    try switch (v, w) {
    | (A(1), _) | (_, B(2)) => if cond() { () } else { () }
    | (B(x), _) | (_, C(x)) => use(x)
    | _ => use(4)
    } catch {
    | Not_found => tryPairInALoop(w, v, n - 1)
    | _ => use(5)
    }
  } else {
    tryPairInALoop(w, v, n - 1)
  }

// `ignore(x)` is `x; ()`: it may use the variable, whatever `x` is.
let ignoreAfterAGuard = v =>
  switch v {
  | A(p) if cond() => {
      use((p, 1))
      use((p, 2))
    }
  | A(_) => ignore(2)
  | B(p) if cond() => {
      use((p, 1))
      use((p, 2))
    }
  | B(_) => ignore(ext(2, 3))
  | C(_) if cond() => ignore(1)
  | C(p) => {
      use((p, 1))
      use((p, 2))
    }
  | D(p) if cond() => {
      use((p, 1))
      use((p, 2))
    }
  | D(_) => use(3)
  }
let valueAfterAGuard = v =>
  switch v {
  | A(p) if cond() => ext(p, p)
  | A(_) => 3
  | B(p) if cond() => ext(p, p)
  | B(_) => num() + 1
  | C(p) if cond() => ext(p, p)
  | C(_) => cond() && cond() ? 1 : 2
  | D(p) if cond() => ext(p, p)
  | D(_) => ext(1, 2)
  }
// Two actions with one key are shared: `ignore(x)` has the key of `x; ()`.
let sharedIgnore = v =>
  switch v {
  | A(_) => ignore(asInt(1))
  | B(_) => use(4)
  | C(_) => asUnit(1)
  | D(_) => use(5)
  }
