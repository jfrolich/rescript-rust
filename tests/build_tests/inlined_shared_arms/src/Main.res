// Functions that are inlined several times in one module, with arms that two
// patterns share. Every call has to run its own copy of the arm.
type t = A | B(int) | C(int, int) | D

let ext = x => x * 10

@inline
let pick = (x, y, wide) =>
  switch (x, y) {
  | (Some(a), None) | (None, Some(a)) =>
    wide ? ext(a) + ext(a + 1) * ext(a + 2) + ext(a + 3) : 0
  | _ => 7
  }

// The small copy of the arm stands before the large one, and after it.
let smallFirst = (p, q, r, s) => {
  let first = pick(p, q, false)
  let second = pick(r, s, true)
  (first, second)
}
let largeFirst = (p, q, r, s) => {
  let first = pick(p, q, true)
  let second = pick(r, s, false)
  (first, second)
}

@inline
let apply = (x, y, k) =>
  switch (x, y) {
  | (D, B(a)) | (B(a), D) => a + 1
  | (B(a), _) | (_, B(a)) => k(a) + 1
  | _ => 100
  }

// One copy of the arm in the callback of the other.
let nested = (p, q, r, s) => apply(q, s, a => apply(p, r, b => a + b))

@inline
let choose = (first, x, y, m, k) =>
  switch (first, x, y) {
  | (true, _, _) => k(x, y)
  | (false, Some(a), None) | (false, None, Some(a)) => ext(a) * ext(a + 1) + ext(a + 2) * ext(a + 3) + m
  | _ => 7
  }
let zero = (_, _) => 0
@inline
let inner = (x, y) => choose(false, x, y, 1000, zero)

// One copy directly in the other: the two arms are in one `switch (exit)`.
let direct = (p, q) => choose(true, p, q, 100, inner)
let directValue = (p, q) => {
  let r = choose(true, p, q, 100, inner)
  r + ext(1)
}

// The last copy has no exit to the shared arm, so the exit in that arm, to the
// last case, is one that nothing counts.
let last = (p, on) => {
  @inline
  let guarded = (x, y, on, m) =>
    switch (x, y) {
    | (A, A) => 3
    | (A, D) | (D, A) if on => ext(1) + ext(m + 1) * ext(m + 2) + ext(m + 3) * m
    | _ => ext(8) + ext(9) * ext(10) + ext(11)
    }
  let u = guarded(A, D, true, p)
  let v = guarded(D, A, true, p)
  let z = guarded(D, A, true, p + 1)
  let w = guarded(A, A, on, 1)
  (u, v, w, z)
}
