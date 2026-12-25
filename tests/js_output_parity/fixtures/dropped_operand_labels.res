// A return gives `false` for `false && X` and `true` for `true || X`. OCaml also
// asks a conditional for its value first and drops that output: there it compiles
// `X`, so the labels of the loops in `X` count.
@val external log: int => unit = "log"
@val external num: int => int = "num"
@val external test: int => bool = "test"
let short = n =>
  if n < 0 {
    false
  } else {
    for i in 0 to 2 { switch num(1) { | 1 => continue | 3 => log(i) | _ => () } }
    test(1) && ({ let z = try { false } catch { | _ => test(2) }; log(4); num(5) == 1 } && (false && (test(3) && { for i in 0 to 2 { switch num(1) { | 1 => continue | 3 => log(i) | _ => () } }; test(n) })))
  }
let rec inCase = (n, b, t) =>
  if n <= 0 || !test(n) {
    b
  } else {
    switch t {
    | "a" => b
    | "b" => true || { for i in 0 to 2 { switch num(388) { | 1 => break | 3 => log(i) | _ => log(0) } }; b }
    | _ => for i in 0 to 2 { switch num(492) { | 1 => break | 3 => log(i) | _ => log(0) } }; b
    }
  }
let rec tailCall = (n, b) =>
  switch num(1) {
  | 2 | 3 => true || { for i in 0 to 2 { switch num(43) { | 1 => break | 3 => log(i) | _ => log(0) } }; tailCall(n - 1, b) }
  | 5 => throw(Not_found)
  | _ => for i in 0 to 2 { switch num(109) { | 1 => break | 3 => log(i) | _ => log(0) } }; b
  }
and other = (n, b) => tailCall(n, b) && true
let nested = (n, b) =>
  if n > 3 {
    if n > 4 {
      false && (false && { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; b })
    } else {
      log(5)
      b
    }
  } else {
    for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
    b
  }
let notRepeated = (n, b) => {
  for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
  test(n) || (true || { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; b })
}
let inFunction = (n, b) =>
  if n > 3 {
    () => false && { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; b }
  } else {
    for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
    () => b
  }
// Both branches are plain values: there is no pass that compiles `X`.
let plain = (n, b) =>
  if n > 3 {
    if n > 4 {
      false && { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; b }
    } else {
      b
    }
  } else {
    for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
    b
  }
let plainBefore = (n, b) => {
  let inner = m =>
    if m > 3 {
      if m > 4 {
        true || { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; b }
      } else {
        b
      }
    } else {
      !b
    }
  for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
  (inner, inner(n))
}
// `false || X` and `X && true` are `X` in a return, but not in that pass: `X` is
// asked for its value there.
let passedOver = b =>
  b &&
  try {
    false || if b { for i in 0 to 2 { switch num(43) { | 1 => break | 3 => log(i) | _ => log(0) } }; test(44) } else { b }
  } catch {
  | _ => !b
  }
let passedOverLeft = (n, b) =>
  if n > 3 {
    if n > 4 {
      (if b { for i in 0 to 2 { switch num(1) { | 1 => break | 3 => log(i) | _ => log(0) } }; test(1) } else { b }) && true
    } else {
      log(5)
      b
    }
  } else {
    for i in 0 to 2 { switch num(2) { | 1 => break | 3 => log(i) | _ => log(0) } }
    b
  }
