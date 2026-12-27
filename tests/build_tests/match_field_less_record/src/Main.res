// Later cases with a record pattern that names no field, `{_}` or `{...rest}`: below a
// record, in a payload, in an or-pattern and behind a guard.
type v = A | B
type e = {q: v, o: v}
type s = {b: bool, e: e, k: v}
type p = P(e) | Q({i: v, j: v}) | N

let guarded = (x, g) =>
  switch x {
  | {e: {q: A, o: A}, b: true, k: _} => 0
  | {b: _, e: {_}, k: A} if g => 1
  | _ => 9
  }

let unguarded = x =>
  switch x {
  | {e: {q: A, o: A}, b: true, k: _} => 0
  | {b: _, e: {_}, k: A} => 1
  | _ => 9
  }

let rest = x =>
  switch x {
  | {e: {q: A, o: A}, b: true, k: _} => (0, None)
  | {b: _, e: {...e as z}, k: A} => (1, Some(z))
  | _ => (9, None)
  }

let payload = x =>
  switch x {
  | (P({q: A, o: A}), true, _) => 0
  | (Q({i: A, j: A}), true, _) => 1
  | (P({_}), _, A) => 2
  | (Q({_}), _, A) => 3
  | _ => 9
  }

let either = x =>
  switch x {
  | ({q: A, o: A}, true, _) => 0
  | ({q: B, _} | {_}, _, A) => 1
  | _ => 9
  }

type u = {x: v, y?: e}

let absent = (u, g) =>
  switch u {
  | {x: A, y: {q: _, o: B}} | {_} if g => 0
  | {y: {_}, _} => 1
  | _ => 9
  }
