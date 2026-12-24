// The valid neighbour of existential_case_tag_argument.res.
type rec e = E('b): e
let f = (x: e, y: [< #A(int) | #B]) =>
  switch (x, y) {
  | (E(_), #A(n)) => n + 1
  | _ => 2
  }
