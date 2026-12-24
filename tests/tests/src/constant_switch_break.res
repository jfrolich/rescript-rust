// A switch on a constant leaves the statements of the matching case, without
// the `break` that ended it.
external magic: 'a => 'b = "%identity"

type letter = A | B | C

let topLevel = switch (magic("A"): letter) {
| A => 1
| B => 2
| C => 3
}

let number = switch (magic(1): int) {
| 1 => 1
| 2 => 2
| _ => 3
}

let inLoop = log =>
  for _ in 0 to 3 {
    let value = switch (magic("A"): letter) {
    | A => 1
    | B => 2
    | C => 3
    }
    log(value)
  }
