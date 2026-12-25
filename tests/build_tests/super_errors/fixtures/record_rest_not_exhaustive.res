// The example of a missing case keeps the rest of the record pattern it is
// made from.
type rest = {b: bool}
type t = {a: int, ...rest}

let bare = (x: t) =>
  switch x {
  | {a: 1, ...rest as others} => others.b
  }

let inTuple = (x: (t, t)) =>
  switch x {
  | ({a: 1, ...rest as one}, _) => one.b
  | (_, {a: 1, ...rest as two}) => two.b
  }

let inOption = (x: option<t>) =>
  switch x {
  | None => true
  | Some({a: 1, ...rest as one}) => one.b
  | Some({a: 2, ...rest as two}) => two.b
  }

// The last case has no rest, and neither has the example.
let plain = (x: t) =>
  switch x {
  | {a: 1, ...rest as others} => others.b
  | {a: 2, _} => true
  }

type params<'a> = {v: 'a}
type box<'a> = {k: bool, ...params<'a>}

let generic = (x: box<int>) =>
  switch x {
  | {k: true, ...params<int> as others} => others.v
  }
