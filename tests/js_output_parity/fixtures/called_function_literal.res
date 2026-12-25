// A function literal called where it is written is reduced before the match is
// compiled, so its constant shares a case with an equal one.
let g0 = x => switch x {
  | 1 => ((a, b) => a + b)(1, 2)
  | 2 => 3
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | _ => 3
}

let h0 = (x, y) => switch (x, y) {
  | (1, _) => ((a, b) => a + b)(1, 2)
  | (2, 1) => 3
  | (2, _) => 4
  | (3, 5) => ((a, b) => a + b)(1, 2)
  | _ => 3
}

let k0 = x => switch x {
  | "a" => ((a, b) => a + b)(1, 2)
  | "b" => 3
  | "c" => 4
  | _ => 3
}

let g1 = x => switch x {
  | 1 => ((a, b) => a - b)(5, 2)
  | 2 => 3
  | 3 => 3
  | 4 => 5
  | 5 => 6
  | _ => 3
}

let h1 = (x, y) => switch (x, y) {
  | (1, _) => ((a, b) => a - b)(5, 2)
  | (2, 1) => 3
  | (2, _) => 4
  | (3, 5) => ((a, b) => a - b)(5, 2)
  | _ => 3
}

let k1 = x => switch x {
  | "a" => ((a, b) => a - b)(5, 2)
  | "b" => 3
  | "c" => 4
  | _ => 3
}

let g2 = x => switch x {
  | 1 => ((a, b) => a && b)(true, false)
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | _ => false
}

let h2 = (x, y) => switch x {
  | 1 if ((a, b) => a && b)(true, false) => 1
  | 1 => 2
  | 2 if y => 3
  | _ => 4
}

let i2 = y => if ((a, b) => a && b)(true, false) { y } else { 3 }

let g3 = x => switch x {
  | 1 => (x => !x)(true)
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | _ => false
}

let h3 = (x, y) => switch x {
  | 1 if (x => !x)(true) => 1
  | 1 => 2
  | 2 if y => 3
  | _ => 4
}

let i3 = y => if (x => !x)(true) { y } else { 3 }

let g4 = x => switch x {
  | 1 => ((a, b) => a > b)(1, 2)
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | _ => false
}

let h4 = (x, y) => switch x {
  | 1 if ((a, b) => a > b)(1, 2) => 1
  | 1 => 2
  | 2 if y => 3
  | _ => 4
}

let i4 = y => if ((a, b) => a > b)(1, 2) { y } else { 3 }
