// A self call left of a constant: a jump where `Lambda.if_` leaves the call in
// the tail, else a test. The body is compiled once, so the labels of the loops
// in it are numbered from zero either way.
@val external num: int => int = "num"
@val external log: int => unit = "log"
@val external test: int => bool = "test"

let rec andFalse = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  andFalse(n - 1) && false
}
let rec orTrue = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  orTrue(n - 1) || true
}
let rec andTrue = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  andTrue(n - 1) && true
}
let rec orFalse = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  orFalse(n - 1) || false
}

// The same with a boolean to the left, which holds the call in its tail.
let rec innerAndFalse = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  (test(n) && innerAndFalse(n - 1)) && false
}
let rec innerOrTrue = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  (test(n) || innerOrTrue(n - 1)) || true
}
let rec innerAndTrue = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  (test(n) && innerAndTrue(n - 1)) && true
}
let rec innerOrFalse = n => {
  for i in 0 to 2 {
    switch num(i) {
    | 1 => break
    | 2 => continue
    | 3 => log(3)
    | _ => log(4)
    }
  }
  (test(n) || innerOrFalse(n - 1)) || false
}

// Two functions deep.
let rec outer = n => {
  let rec inner = m => {
    for i in 0 to m {
      switch num(i) {
      | 1 => break
      | 2 => continue
      | 3 => log(3)
      | _ => log(4)
      }
    }
    inner(m - 1) && false
  }
  log(inner(n) ? 1 : 2)
  outer(n - 1) || true
}

// The copy of a record in a looped function.
type r = {x: int, y: int, z: int}
let rec copied = (r, n) => n == 0 ? {...r, x: 1, y: 2} : copied(r, n - 1)
