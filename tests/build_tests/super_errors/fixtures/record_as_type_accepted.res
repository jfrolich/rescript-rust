// An immutable field the pattern takes apart has the type of its pattern, so
// a parameter that is in no other field may change.
type t<'a> = {k: option<'a>, n: int}
type two<'a, 'b> = {left: option<'a>, right: option<'b>}
type optional<'a> = {o?: 'a, m: int}
type poly<'a> = {id: 'b. 'b => 'b, p: option<'a>}
type mut<'a> = {mutable c: int, d: option<'a>}
type box<'a> = Box(t<'a>) | Empty

let field = (x: t<int>): t<string> =>
  switch x {
  | {k: None} as y => y
  | _ => {k: Some(""), n: 1}
  }

let one = (x: two<int, bool>): two<string, bool> =>
  switch x {
  | {left: None} as y => y
  | {right} => {left: None, right}
  }

let optional = (x: optional<int>): optional<string> =>
  switch x {
  | {o: ?None} as y => y
  | _ => {m: 1}
  }

let poly = (x: poly<int>): poly<string> =>
  switch x {
  | {p: None} as y => y
  | {id} => {id, p: None}
  }

let mutableField = (x: mut<int>): mut<string> =>
  switch x {
  | {d: None} as y => y
  | {c} => {c, d: None}
  }

let tuple = (x: (t<int>, int)): (t<string>, int) =>
  switch x {
  | ({k: None}, 1) as y => y
  | _ => ({k: None, n: 1}, 2)
  }

let constructor = (x: box<int>): box<string> =>
  switch x {
  | (Box({k: None}) | Empty) as y => y
  | _ => Empty
  }

let or = (x: t<int>): t<string> =>
  switch x {
  | ({k: None, n: 1} | {k: None, n: 2}) as y => y
  | _ => {k: None, n: 1}
  }

let same = (x: t<int>): t<int> =>
  switch x {
  | {n: 1} as y => y
  | _ => x
  }

let nothing = (x: t<int>): t<int> =>
  switch x {
  | {_} as y => y
  }
