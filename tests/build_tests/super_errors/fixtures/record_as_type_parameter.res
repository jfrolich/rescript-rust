// `y` is the matched value: the pattern says nothing about `k`, so its type
// stays `option<int>`.
type t<'a> = {k: option<'a>, n: int}

let f = (x: t<int>): t<string> =>
  switch x {
  | {n: 1} as y => y
  | _ => {k: Some(""), n: 1}
  }
