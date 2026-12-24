// gadt_case_tag_argument.res with an existential and no type parameter.
type rec e = E('b): e
let f = (x: e, y: [< #A(string) | #B]) =>
  switch (x, y) {
  | (E(_), #A(n)) => n + 1
  | _ => 2
  }
