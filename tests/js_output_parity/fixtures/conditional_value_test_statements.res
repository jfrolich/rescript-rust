// The result of a conditional is declared before the statements of its test.
@val external num: int => int = "num"
@val external use: int => unit = "use"
exception Stop(int)

let loopInTest = (p, q) =>
  p +
  if (
    {
      let total = ref(0)
      for i in 0 to 2 {
        total := total.contents + i * p
      }
      total.contents
    }
  ) > 3 {
    try num(q) catch {
    | Stop(n) => n
    }
  } else {
    p
  }

let tryInTest = (p, q) =>
  p +
  if (
    try num(p) catch {
    | Stop(_) => 3
    }
  ) == 0 {
    num(p)
  } else {
    switch q {
    | Some(1) => throw(Stop(1))
    | Some(n) => n
    | None => 0
    }
  }

let conditionalInTest = (p, q) => {
  let first = p + if (if num(p) > 1 { use(p); num(q) } else { q }) > 2 { use(q); p } else { q }
  first + if num(first) > 1 { use(p); p } else { q }
}

let inArgument = (p, q) =>
  num(if { use(p); num(p) > 1 } { use(q); 1 } else { 2 }) + num(if { use(q); num(q) > 1 } { 1 } else { 2 })
