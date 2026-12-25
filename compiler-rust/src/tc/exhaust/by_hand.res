type rec g<_> = Gi(int): g<int> | Gb(bool): g<bool> | Ga: g<'a>
type sub = A | B(bool)
type sup = | ...sub | C
type tags = [#a | #c]
@unboxed type inner = | @as("a") Ia | Is(string)
@unboxed type outer = | @as("a") Oa | Oi(inner)
@unboxed type number = | @as(1) One | Tag([#1 | #2])
@val external c: unit => bool = "c"

// Two types in one column, met when an or-pattern before it is set aside.
let twoTypes = (type a, x: (g<a>, a)) =>
  switch x {
  | (Gi(_), 1) => 0
  | (Gb(_), true) => 1
  | (_ | Ga, _) => 2
  }

// A dict pattern of an earlier case does not count for warning 56.
let dictBefore = (x: (dict<int>, g<int>)) =>
  switch x {
  | (dict{}, Gi(_)) => 0
  | (dict{}, Ga) => 1
  | (dict{"k": _}, _) => 2
  | _ => 3
  }
let noDictBefore = (x: (int, g<int>)) =>
  switch x {
  | (_, Gi(_)) => 0
  | (_, Ga) => 1
  | (1, _) => 2
  | _ => 3
  }

// The outermost literal is the one named.
let nested = (x: outer) =>
  switch x {
  | Oi(Is("a")) => 0
  | _ => 1
  }
let number = (x: number) =>
  switch x {
  | Tag(#1) => 0
  | _ => 1
  }

// Tags that may be there, that must be, and that no case names.
let maybe = (x: [< #a | #b(int) | #c]) =>
  switch x {
  | #a => 0
  | #b(_) => 1
  }
let must = (x: [< #a | #b | #c > #a #c]) =>
  switch x {
  | #a => 0
  | #b => 1
  }
let twice = (x: ([< #a | #b | #c], [< #a | #b | #c])) =>
  switch x {
  | (#a, #a) => 0
  | (#b, #b) => 1
  | (#a, #b) => 2
  }
let afterwards = x => {
  let first = switch x { | #a => 0 | #b => 1 }
  let second = switch x { | #a => 0 | _ => 1 }
  first + second
}
let open_ = x =>
  switch x {
  | (#a, true) => 0
  | (#b, _) => 1
  | (_, false) => 2
  | (#c, true) => 3
  }

// The parts of a spread are not reported, those written are.
let spread = (x: sup) =>
  switch x {
  | A => 0
  | ...sub => 1
  | C => 2
  }
let spreadOfTags = (x: [#a | #b | #c]) =>
  switch x {
  | #a => 0
  | #...tags => 1
  | #b => 2
  }
let written = (x: [#a | #b | #c]) =>
  switch x {
  | #a => 0
  | #a | #c => 1
  | #b => 2
  }
let inSpread = (x: (sup, bool)) =>
  switch x {
  | (A, _) => 0
  | (...sub, true) | (C, true) => 1
  | (_, false) => 2
  }

// A type without values: asked only of a case after one that counts.
type rec only<_> = Only: only<int>
let firstCase = (x: option<only<bool>>) =>
  switch x {
  | Some(_) => 0
  | None => 1
  }
let afterGuarded = (x: option<only<bool>>) =>
  switch x {
  | None if c() => 0
  | Some(_) => 1
  | None => 2
  }
let laterCase = (x: option<only<bool>>) =>
  switch x {
  | None => 0
  | Some(_) => 1
  }

// `None` in the `Some` that typing puts around the pattern of an optional field.
type none = None
type optional = {a: bool, d?: none}
let written = (x: optional) =>
  switch x {
  | {d: _, a: true} | {d: ?None, a: true} => 0
  }
let present = (x: optional) =>
  switch x {
  | {d: _, a: true} | {d: ?None} => 0
  }

// The names are printed sorted by their text, and there are more than 64.
@val external k: array<int> => bool = "k"
let many = (x: (array<int>, array<int>)) =>
  switch x {
  | ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69], _) | (_, [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69]) if k([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69]) => 0
  | _ => 1
  }

// `y` is full as `#B` is in no pattern, so `x` stays open.
let bounded = (x, y) =>
  switch (x, y) {
  | (#P, _) => 0
  | (_, (#A: [< #A | #B])) => 1
  }

// The columns of a record are in the order declared when ambiguous variables are
// looked for, whichever field is written first, and those of a dict in the order in
// which the match names the keys.
type fields = {a: option<int>, b: int, c: bool, d: int}
@val external uses: 'a => bool = "uses"
let last_field_first = (x: fields) =>
  switch x {
  | {a: Some(z), b: _, d: 0 .. 1} | {c: true, d: 0 as z} if uses(z) => 0
  | _ => 2
  }
let first_field_last = (x: (fields, int)) =>
  switch x {
  | ({d: 0 .. 1, c: false | true}, z) | ({a: Some(1 as z), d: 0}, _) if uses(z) => 1
  | _ => 2
  }
let key_of_an_earlier_case = (x: dict<int>) =>
  switch x {
  | dict{"b": 1} if uses(1) => 0
  | dict{"a": 3, "b": z, "c": 2 .. 5}
  | dict{"a": z, "b": 2, "c": 3}
  | dict{"a": 0 .. 1, "b": z, "c": 0 .. 1} if uses(z) => 1
  | _ => 4
  }

// The last side is the first row then, and when that is `dict{}` the entries of the
// others are not looked at.
type letter = L | M
let no_key_first = (x: (dict<int>, letter, int, int)) =>
  switch x {
  | (dict{}, L, z, _) | (dict{"a": 1}, M, _, z) | (dict{"a": 2}, M, z, _) if uses(z) => 0
  | _ => 1
  }
let no_key_last = (x: (dict<int>, letter, int, int)) =>
  switch x {
  | (dict{"a": 1}, M, _, z) | (dict{"a": 2}, M, z, _) | (dict{}, L, z, _) if uses(z) => 0
  | _ => 1
  }

// A match whose only dict pattern has no key has a dict pattern.
type rec index<_> = II: index<int> | IS: index<string>
let no_key_and_unreachable = (x: (index<int>, dict<int>)) =>
  switch x {
  | (II, dict{}) => 0
  | _ => 1
  }
let no_key_and_unused = (x: (dict<int>, index<string>)) =>
  switch x {
  | (dict{}, IS) => 0
  | (_, IS) | _ => 1
  }

// Three sides, two of them compatible: `(_, true)` is of use only for what the side
// before it leaves, and the last for nothing.
let sides = (x: (letter, bool)) =>
  switch x {
  | (L, _) | (M, true) | (_, true) => 0
  | _ => 1
  }

// Of two reasons `null` comes first: OCaml's `compare` puts a constructor without an
// argument before the others.
@unboxed type below = | @as("a") Ba | @as(null) Bn | Bs(string)
@unboxed type above = | @as("a") Aa | @as(null) An | Ab(below)
let two_reasons = (x: above) =>
  switch x {
  | Ab(Ba | Bn) => 1
  | _ => 0
  }
