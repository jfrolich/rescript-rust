// `a: A` and `a: ?Some(A)` match the same values. The first two switches write the
// optional field in both ways and have a guard that can be false.
type v = A | B
type s = {a?: v, c: v}

let closed = (x: (s, s), k: bool) =>
  switch x {
  | (_, {c: A, a: A, _}) => 0
  | ({c: A, _}, _) => 1
  | ({c: B, _}, {a: ?Some(A), _} | {a: ?Some(B), _}) if k => 2
  | ({a: B, _}, {a: ?Some(_), _}) => 3
  | _ => 9
  }

@@warning("-8")

let partial = (x: (s, s), k: bool) =>
  switch x {
  | (_, {c: A, a: A, _}) => 0
  | ({c: A, _}, _) => 1
  | ({c: B, _}, {a: ?Some(A), _} | {a: ?Some(B), _}) if k => 2
  | ({a: B, _}, {a: ?Some(_), _}) => 3
  }
