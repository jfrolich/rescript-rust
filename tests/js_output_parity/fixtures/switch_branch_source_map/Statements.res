// Branches that are assignments, throws or conditionals, and the two forms of
// `if` that fold or keep such branches.
open Shapes

let binding = n => {
  let r = if n > num(9) {
    use(1)
    num(1)
  } else {
    use(2)
    num(2)
  }
  use(r)
  use(r)
  num(r)
}
let fold = n => {
  let r = if n > num(9) { num(1) } else { num(2) }
  use(r)
  use(r)
  num(r)
}
let ret = n => if n > num(9) { use(1); num(1) } else { use(2); num(2) }
let eff = n => { if n > num(9) { use(1); use(3) } else { use(2); use(4) }; use(5) }
let effSwitch = x => {
  let _ = switch x {
  | "a" =>
    use(1)
    num(1)
  | _ =>
    use(2)
    num(2)
  }
  use(5)
}
let ignoreSwitch = x => {
  ignore(switch x {
  | "a" =>
    use(1)
    num(1)
  | "b" =>
    use(3)
    num(3)
  | _ =>
    use(2)
    num(2)
  })
  use(5)
}
type cell = {mutable contents: int}
let assignOne = (x, r) => {
  switch x {
  | "a" => r.contents = 1
  | _ => use(2); use(num(3))
  }
  use(5)
}
let assignMixed = (x: Shapes.node, r) => {
  switch x {
  | Empty => use(1); use(num(3))
  | _ => r.contents = 1
  }
  use(5)
}
let nestedIf = (x, c, r) => {
  switch x {
  | "a" => r.contents = 1
  | _ => if c { use(1); use(2) } else { use(3); use(4) }
  }
  use(5)
}
let nestedSwitch = (x, y, r) => {
  switch x {
  | "a" => r.contents = 1
  | _ => switch y { | "b" => use(1); use(2) | _ => r.contents = 3 }
  }
  use(5)
}
let suffix = (x, r) => {
  switch x {
  | "a" => use(1); use(9)
  | _ => r.contents = 3; use(9)
  }
  use(5)
}
let thrown = x => {
  switch x {
  | "a" => use(1); throw(Not_found)
  | "b" => use(1); throw(Not_found)
  | _ => use(3)
  }
  use(5)
}

// The store is `(r.contents = 3, undefined)` until the sequence is joined.
let storeFirst = (x, r) => {
  switch x {
  | "a" => r.contents = 3; use(9)
  | _ => use(1); r.contents = 3
  }
  use(5)
}
let storeFirstIf = (c, r) => {
  if c { r.contents = 3; use(9) } else { use(1); r.contents = 3 }
  use(5)
}

// One branch needs statements, so OCaml compiles both as effects
// (compiler/core/lam_compile.ml:1663-1700).
let storeLastIf = (c, r) => {
  if c { use(1); r.contents = 3 } else { for i in 0 to 3 { use(i) } }
  use(5)
}
let storeLastElse = (c, r) => {
  if c { for i in 0 to 3 { use(i) } } else { use(1); r.contents = 3 }
  use(5)
}
let storeLastSwitch = (x, r) => {
  switch x {
  | "a" => use(1); r.contents = 3
  | "b" => for i in 0 to 3 { use(i) }
  | _ => use(2); r.contents = 4
  }
  use(5)
}
