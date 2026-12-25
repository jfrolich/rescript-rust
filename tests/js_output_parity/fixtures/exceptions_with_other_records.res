// The inline records of two exceptions stand in one column of a match and
// have different numbers of labels.
exception One({x: int})
exception Two({y: int, z: int})

// The rows of `Two` are no fallback for a value that is `One`.
let nested = (e, n) =>
  switch (e, n) {
  | (One({x: 0}), 0) => 1
  | (Two({y: 0, z: 0}), 1) => 2
  | (One({x: 1}), _) => 3
  | (Two({y: 1}), 2) => 4
  | _ => 0
  }

let guarded = (e, g) =>
  switch e {
  | (One({x: _}) | _) if g => 1
  | Two({y: 0}) => 2
  | _ => 0
  }

let results = [
  nested(One({x: 0}), 0),
  nested(One({x: 0}), 1),
  nested(Two({y: 0, z: 0}), 1),
  nested(One({x: 1}), 5),
  nested(Two({y: 1, z: 3}), 2),
  guarded(One({x: 1}), true),
  guarded(Two({y: 0, z: 1}), false),
  guarded(One({x: 1}), false),
]
