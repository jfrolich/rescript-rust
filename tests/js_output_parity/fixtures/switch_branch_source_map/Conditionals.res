// Branches that end in a conditional, which is one value with what precedes it
// when both of its branches are, and branches where one side needs statements.
@val external use: 'a => unit = "use"
@val external num: 'a => int = "num"
type cell = {mutable contents: int}
let branches = (x, c, r) => {
  switch x {
  | "a" => use(1); if c { use(2) }
  | "b" => use(1); if c { use(2) } else { r.contents = 1 }
  | "c" => use(1); if c { use(2); r.contents = 4 } else { use(3); r.contents = 1 }
  | "d" => use(1); r.contents = 2; if c { use(2) }
  | "e" => if c { use(1); use(2) } else { use(1); r.contents = 9 }
  | _ => use(1); use(8); if c { () } else { use(3); r.contents = 1 }
  }
  use(5)
}
let conditionals = (c, d, r) => {
  if c { use(1); if d { use(2) } } else { for i in 0 to 3 { use(i) } }
  if c { use(1); if d { use(2); r.contents = 4 } else { r.contents = 5 } } else { for i in 0 to 3 { use(i) } }
  if c { use(1); r.contents = 4 } else if d { use(2); r.contents = 5 } else { for i in 0 to 3 { use(i) } }
  if c { if d { use(2); r.contents = 6 } else { use(3); r.contents = 5 } } else { for i in 0 to 3 { use(i) } }
  if c { use(1); if d { use(2) } } else { use(1); r.contents = 4 }
  if c { use(1); if d { use(2) } }
  use(1)
  if d { use(2) }
  use(num(3)); r.contents = 7
  if c && d { use(1); r.contents = 4 }
  if c { r.contents = 4 } else { for i in 0 to 3 { use(i) } }
  use(5)
}
let nested = (x, c, r) => {
  try { if c { use(1); r.contents = 4 } else { use(2); r.contents = 5 } } catch { | _ => use(1); r.contents = 6 }
  while c { switch x { | 1 => use(1); r.contents = 6 | _ => use(2); if num(1) > 2 { use(3) } } }
  use(3)
}
let values = (x, c, r) => {
  switch x { | "a" => use(1); if num(1) > 2 { () } | _ => use(1); if num(1) > 2 { () } }
  switch x { | "a" => use(1); if num(1) > 2 { use(3) } else { use(4) } | _ => use(2); if num(1) > 2 { use(3) } else { use(4) } }
  switch x { | "a" => if num(1) > 2 { use(3) } else { use(4) }; use(7) | _ => use(2); if num(1) > 2 { use(3) } else { use(4) } }
  switch x { | "a" => use(1); switch c { | 1 => use(3) | _ => use(4) } | _ => use(2); switch c { | 1 => use(3) | _ => use(4) } }
  switch x { | "a" => use(1); switch c { | 1 => use(3) | _ => use(4) } | _ => use(1); switch c { | 1 => use(3) | _ => use(4) } }
  switch x { | "a" => use(1); if c == 1 { switch x { | "b" => use(3) | _ => use(4) } } else { use(8) } | _ => r.contents = 3 }
  use(5)
}
