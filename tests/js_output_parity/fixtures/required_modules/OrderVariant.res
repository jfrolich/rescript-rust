// The constructors that `_` stands for become the last group of cases, so there
// is no default that is compiled first.
@val external log: 'a => unit = "console.log"
type t = A | B | C | D | E
let f = x =>
  switch x {
  | A => 1
  | B =>
    let _ = Effects.k
    2
  | C => 3
  | _ =>
    let _ = import(Effects.other)
    4
  }
