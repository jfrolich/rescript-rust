// The fields of a record that an exception, or a constructor added to an open type,
// spreads into its inline record.
type r = {x: int, @as("why") y: string}
type p<'a> = {value: 'a, mutable count: int}

exception E({...r})
exception F({...p<int>, last: bool})

type t = ..
type t += A({...r, z: int}) | B({...p<string>})

let e = E({x: 1, y: "a"})
let f = F({value: 1, count: 2, last: true})
let a = A({x: 1, y: "a", z: 3})
let b = B({value: "b", count: 0})

let read = e =>
  switch e {
  | E({x, y}) => (x, y)
  | F(r) =>
    r.count = r.count + 1
    (r.value, "")
  | _ => (0, "")
  }

let other = v =>
  switch v {
  | A({x, z}) => x + z
  | B({count}) => count
  | _ => 0
  }
