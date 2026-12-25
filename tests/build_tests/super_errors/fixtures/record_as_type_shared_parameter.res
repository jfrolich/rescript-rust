// The parameter is in a field the pattern takes apart and in one it leaves out.
type t<'a> = {k: option<'a>, l: array<'a>}

let f = (x: t<int>): t<string> =>
  switch x {
  | {k: None} as y => y
  | _ => {k: Some(""), l: []}
  }
