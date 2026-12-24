// Every construct with more than one part, each part with a loop that needs a
// label: the numbers of the labels show the order in which the parts are
// compiled, which is not always the order in which they stand.
@val external log: 'a => unit = "console.log"
type t = Leaf(int) | Node(int, int)
type m = X | Y | P(int) | Q(int, int) | W(string)
@unboxed type u = S(string) | N(float) | B(bool) | @as(null) Nl
let try_catch = (xs, x, y) => {
  let r = ref(0)
  try { for i in 0 to x { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } } catch { | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let try_finally = (xs, x, y) => {
  let r = ref(0)
  try { for i in 0 to x { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } } catch { | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } } finally { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } }
  r.contents
}
let only_finally = (xs, x, y) => {
  let r = ref(0)
  try { for i in 0 to x { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } } finally { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } }
  r.contents
}
let ifelse = (xs, x, y) => {
  let r = ref(0)
  if x { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } } else { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let mixed = (xs, x, y) => {
  let r = ref(0)
  switch x { | X => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | Y => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | P(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } | Q(_, _) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 13 => log(13) | _ => r := i } } | W(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 14 => log(14) | _ => r := i } } }
  r.contents
}
let mixed_def = (xs, x, y) => {
  let r = ref(0)
  switch x { | X => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | P(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } }
  r.contents
}
let int3 = (xs, x, y) => {
  let r = ref(0)
  switch x { | 1 => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | 2 => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | 3 => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 13 => log(13) | _ => r := i } } }
  r.contents
}
let int1 = (xs, x, y) => {
  let r = ref(0)
  switch x { | 1 => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let str1 = (xs, x, y) => {
  let r = ref(0)
  switch x { | "a" => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let str3 = (xs, x, y) => {
  let r = ref(0)
  switch x { | "a" => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | "b" => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | "c" => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 13 => log(13) | _ => r := i } } }
  r.contents
}
let untag = (xs, x, y) => {
  let r = ref(0)
  switch x { | S(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | N(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | B(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } | Nl => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 13 => log(13) | _ => r := i } } }
  r.contents
}
let untag2 = (xs, x, y) => {
  let r = ref(0)
  switch x { | S(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | _ => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let poly2 = (xs, x, y) => {
  let r = ref(0)
  switch x { | #a => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | #b => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let poly3 = (xs, x, y) => {
  let r = ref(0)
  switch x { | #a => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | #b => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | #c => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } }}
  r.contents
}
let opt = (xs, x, y) => {
  let r = ref(0)
  switch x { | Some(_) => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | None => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let lst = (xs, x, y) => {
  let r = ref(0)
  switch x { | list{} => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | list{_, ..._} => for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let catch = (xs, x, y) => {
  let r = ref(0)
  switch (x, y) { | (1, _) | (_, 2) => for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } } | (3, _) | (_, 4) => for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } | _ => for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } }
  r.contents
}
let args = (xs, x, y) => {
  let r = ref(0)
  log(({ for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 }, { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 }, { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } }; 12 }))
  r.contents
}
let call = (xs, x, y) => {
  let r = ref(0)
  log(x({ for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 }, { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 }))
  r.contents
}
let andor = (xs, x, y) => {
  let r = ref(0)
  if {for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; x} && {for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; y} { log(1) }
  r.contents
}
let letv = (xs, x, y) => {
  let r = ref(0)
  let z = if x { { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } } else { { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } }; log(z)
  r.contents
}
let argif = (xs, x, y) => {
  let r = ref(0)
  log(if x { { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } } else { { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } })
  r.contents
}
let arg2 = (xs, x, y) => {
  let r = ref(0)
  log(switch x { | Leaf(_) => { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } | Node(_, _) => { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } })
  r.contents
}
let let2 = (xs, x, y) => {
  let r = ref(0)
  let z = switch x { | Leaf(_) => { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } | Node(_, _) => { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } }; log(z)
  r.contents
}
let forr = (xs, x, y) => {
  let r = ref(0)
  for i in { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } to { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } { log(i); for i in 0 to i { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } }
  r.contents
}
let whil = (xs, x, y) => {
  let r = ref(0)
  while {for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; x} { for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } } }
  r.contents
}
let rec2 = (xs, x, y) => {
  let r = ref(0)
  let z = {"a": { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 }, "b": { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 }}; log(z)
  r.contents
}
let argtry = (xs, x, y) => {
  let r = ref(0)
  log(try { { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 10 => log(10) | _ => r := i } }; 10 } } catch { | _ => { for i in 0 to y { switch xs { | 1 => break | 2 => continue | 11 => log(11) | _ => r := i } }; 11 } } finally { for i in 0 to 5 { switch xs { | 1 => break | 2 => continue | 12 => log(12) | _ => r := i } } })
  r.contents
}
