// Arms of inline records that are equal but for the constructor print as one
// body, whatever the number of fields. From ten fields on, matching leaves them
// apart and the switch joins them.

type event =
  | Aa({s: string, id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string})
  | Bb({s: string, id: string})
  | N(int)

let two = (event: event) =>
  switch event {
  | Aa({id}) => Some(`t-${id}`)
  | Bb({id}) => Some(`t-${id}`)
  | N(_) => None
  }

type many =
  | A({id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string})
  | B({id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string})
  | C({id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string})
  | D({id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string, z10: string, z11: string, z12: string, z13: string, z14: string, z15: string, z16: string, z17: string, z18: string, z19: string, z20: string, z21: string, z22: string, z23: string})
  | E(string)
  | F

let nine = (x: many) =>
  switch x {
  | A({id}) => id ++ "a"
  | B({id}) => id ++ "b"
  | C({id}) => id ++ "a"
  | D({id}) => id ++ "a"
  | E(_) | F => "-"
  }

let three = (x: many) =>
  switch x {
  | B({id}) => `t-${id}`
  | C({id}) => `t-${id}`
  | D({id}) => `t-${id}`
  | A(_) => "a"
  | E(s) => s
  | F => ""
  }

let interleaved = (x: many) =>
  switch x {
  | B({id, z1}) => id ++ z1
  | A({id}) => id
  | C({id, z1}) => id ++ z1
  | D({id}) => id
  | E(_) | F => ""
  }

// Equal to the arm of another constructor with its payload in the same place.
let likeDefault = (x: many) =>
  switch x {
  | B(_) => "same"
  | C({id}) => id
  | D({id}) => id
  | _ => "same"
  }

let nested = (x: many, y: many) =>
  switch x {
  | C({id}) =>
    switch y {
    | B({id: other}) => id ++ other
    | D({id: other}) => id ++ other
    | _ => id
    }
  | D({id}) =>
    switch y {
    | B({id: other}) => id ++ other
    | D({id: other}) => id ++ other
    | _ => id
    }
  | _ => ""
  }

// The field stands at another place: two bodies.
type moved =
  | P({id: string, s: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string})
  | Q({s: string, id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string})
  | R({s: string, id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string})
  | S(int)

let moved = (x: moved) =>
  switch x {
  | P({id}) => `t-${id}`
  | Q({id}) => `t-${id}`
  | R({id}) => `t-${id}`
  | S(_) => ""
  }

type cell =
  | K({mutable n: int, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string})
  | L({mutable n: int, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string, z10: string})
  | M({mutable n: int, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string, z10: string, z11: string})
  | O(int)

let write = (x: cell) =>
  switch x {
  | K(r) => r.n = 1
  | L(r) => r.n = 1
  | M(r) => r.n = 1
  | O(_) => ()
  }

let update = (x: cell) =>
  switch x {
  | K(r) => {
      r.n = r.n + 1
      r.n
    }
  | L(r) => {
      r.n = r.n + 1
      r.n
    }
  | M(r) => {
      r.n = r.n + 2
      r.n
    }
  | O(n) => n
  }
