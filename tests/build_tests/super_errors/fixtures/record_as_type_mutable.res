// A mutable field can change after the match, so `None` says nothing about it.
type t<'a> = {mutable k: option<'a>, n: int}

let f = (x: t<int>): t<string> =>
  switch x {
  | {k: None} as y => y
  | _ => {k: Some(""), n: 1}
  }
