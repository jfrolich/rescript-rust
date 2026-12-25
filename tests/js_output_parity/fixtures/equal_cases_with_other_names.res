// Two cases that differ only in the name of a variable are one case.
let first = x =>
  switch x {
  | [(99 | 101), _] => 3
  | [99, v1] => 2
  | _ => 0
  }

@val external f: int => int = "f"

let calls = x =>
  switch x {
  | "a" => {
      let one = f(1)
      one + one
    }
  | "b" => 3
  | "c" => {
      let other = f(1)
      other + other
    }
  | _ => 0
  }
