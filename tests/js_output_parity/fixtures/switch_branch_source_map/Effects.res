// Effect position. A branch of expressions is one comma expression
// (compiler/core/js_output.ml:127-137): where `if` folds two of them into a
// conditional expression neither keeps a mapping of its own.
open Shapes

// One expression per branch.
let single_stringOne = x => {
  switch x {
  | "a" => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_stringMany = x => {
  switch x {
  | "a" => use(1)
  | "b" => use(2)
  | "c" => use(3)
  | _ => use(4)
  }
  use(0)
  num(0)
}
let single_intOne = x => {
  switch x {
  | 1 => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_intMany = x => {
  switch x {
  | 1 => use(1)
  | 2 => use(2)
  | 3 => use(3)
  | 7 => use(4)
  | _ => use(5)
  }
  use(0)
  num(0)
}
let single_constOne = x => {
  switch x {
  | Red => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_constAll = x => {
  switch x {
  | Red => use(1)
  | Green => use(2)
  | Blue => use(3)
  | Black => use(4)
  }
  use(0)
  num(0)
}
let single_constMany = x => {
  switch x {
  | Red => use(1)
  | Green => use(2)
  | Blue => use(3)
  | _ => use(4)
  }
  use(0)
  num(0)
}
let single_blockOne = x => {
  switch x {
  | Circle(_) => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_blockTwo = x => {
  switch x {
  | Circle(_) => use(1)
  | Square(_) => use(2)
  | _ => use(3)
  }
  use(0)
  num(0)
}
let single_blockAll = x => {
  switch x {
  | Circle(_) => use(1)
  | Square(_) => use(2)
  | Line(_) => use(3)
  | Dot(_) => use(4)
  }
  use(0)
  num(0)
}
let single_mixedConst = x => {
  switch x {
  | Empty => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_mixedBlock = x => {
  switch x {
  | Leaf(_) => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_mixedBoth = x => {
  switch x {
  | Empty => use(1)
  | Leaf(_) => use(2)
  | _ => use(3)
  }
  use(0)
  num(0)
}
let single_mixedAll = x => {
  switch x {
  | Empty => use(1)
  | Unknown => use(2)
  | Leaf(_) => use(3)
  | Pair(_) => use(4)
  | Tree(_) => use(5)
  }
  use(0)
  num(0)
}
let single_pairAll = x => {
  switch x {
  | Nothing => use(1)
  | Just(_) => use(2)
  }
  use(0)
  num(0)
}
let single_untaggedOne = x => {
  switch x {
  | Bool(_) => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_untaggedMany = x => {
  switch x {
  | Bool(_) => use(1)
  | Num(_) => use(2)
  | Str(_) => use(3)
  | _ => use(4)
  }
  use(0)
  num(0)
}
let single_untaggedNull = x => {
  switch x {
  | Null => use(1)
  | _ => use(2)
  }
  use(0)
  num(0)
}
let single_untaggedAll = x => {
  switch x {
  | Null => use(1)
  | Bool(_) => use(2)
  | Num(_) => use(3)
  | Str(_) => use(4)
  | Arr(_) => use(5)
  }
  use(0)
  num(0)
}
let single_literalMixed = x => {
  switch x {
  | Auto => use(1)
  | Text(_) => use(2)
  | _ => use(3)
  }
  use(0)
  num(0)
}
let single_polyMany = x => {
  switch x {
  | #a => use(1)
  | #b => use(2)
  | #c => use(3)
  | _ => use(4)
  }
  use(0)
  num(0)
}

// A sequence of expressions per branch.
let stringOne = x => {
  switch x {
  | "a" => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let stringMany = x => {
  switch x {
  | "a" => use(1); use(num(1))
  | "b" => use(2); use(num(2))
  | "c" => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let intOne = x => {
  switch x {
  | 1 => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let intMany = x => {
  switch x {
  | 1 => use(1); use(num(1))
  | 2 => use(2); use(num(2))
  | 3 => use(3); use(num(3))
  | 7 => use(4); use(num(4))
  | _ => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let constOne = x => {
  switch x {
  | Red => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let constAll = x => {
  switch x {
  | Red => use(1); use(num(1))
  | Green => use(2); use(num(2))
  | Blue => use(3); use(num(3))
  | Black => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let constMany = x => {
  switch x {
  | Red => use(1); use(num(1))
  | Green => use(2); use(num(2))
  | Blue => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let blockOne = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let blockTwo = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | Square(_) => use(2); use(num(2))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let blockAll = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | Square(_) => use(2); use(num(2))
  | Line(_) => use(3); use(num(3))
  | Dot(_) => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let mixedConst = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let mixedBlock = x => {
  switch x {
  | Leaf(_) => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let mixedBoth = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | Leaf(_) => use(2); use(num(2))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let mixedAll = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | Unknown => use(2); use(num(2))
  | Leaf(_) => use(3); use(num(3))
  | Pair(_) => use(4); use(num(4))
  | Tree(_) => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let pairAll = x => {
  switch x {
  | Nothing => use(1); use(num(1))
  | Just(_) => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let untaggedOne = x => {
  switch x {
  | Bool(_) => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let untaggedMany = x => {
  switch x {
  | Bool(_) => use(1); use(num(1))
  | Num(_) => use(2); use(num(2))
  | Str(_) => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let untaggedNull = x => {
  switch x {
  | Null => use(1); use(num(1))
  | _ => use(2); use(num(2))
  }
  use(0)
  num(0)
}
let untaggedAll = x => {
  switch x {
  | Null => use(1); use(num(1))
  | Bool(_) => use(2); use(num(2))
  | Num(_) => use(3); use(num(3))
  | Str(_) => use(4); use(num(4))
  | Arr(_) => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let literalMixed = x => {
  switch x {
  | Auto => use(1); use(num(1))
  | Text(_) => use(2); use(num(2))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let polyMany = x => {
  switch x {
  | #a => use(1); use(num(1))
  | #b => use(2); use(num(2))
  | #c => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}

// Equal branches.
let grouped_stringOne = x => {
  switch x {
  | "a" => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_stringMany = x => {
  switch x {
  | "a" => use(1); use(num(1))
  | "b" => use(1); use(num(1))
  | "c" => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let grouped_intOne = x => {
  switch x {
  | 1 => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_intMany = x => {
  switch x {
  | 1 => use(1); use(num(1))
  | 2 => use(1); use(num(1))
  | 3 => use(3); use(num(3))
  | 7 => use(4); use(num(4))
  | _ => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let grouped_constOne = x => {
  switch x {
  | Red => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_constAll = x => {
  switch x {
  | Red => use(1); use(num(1))
  | Green => use(1); use(num(1))
  | Blue => use(3); use(num(3))
  | Black => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let grouped_constMany = x => {
  switch x {
  | Red => use(1); use(num(1))
  | Green => use(1); use(num(1))
  | Blue => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let grouped_blockOne = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_blockTwo = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | Square(_) => use(1); use(num(1))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let grouped_blockAll = x => {
  switch x {
  | Circle(_) => use(1); use(num(1))
  | Square(_) => use(1); use(num(1))
  | Line(_) => use(3); use(num(3))
  | Dot(_) => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let grouped_mixedConst = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_mixedBlock = x => {
  switch x {
  | Leaf(_) => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_mixedBoth = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | Leaf(_) => use(1); use(num(1))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let grouped_mixedAll = x => {
  switch x {
  | Empty => use(1); use(num(1))
  | Unknown => use(1); use(num(1))
  | Leaf(_) => use(3); use(num(3))
  | Pair(_) => use(4); use(num(4))
  | Tree(_) => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let grouped_pairAll = x => {
  switch x {
  | Nothing => use(1); use(num(1))
  | Just(_) => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_untaggedOne = x => {
  switch x {
  | Bool(_) => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_untaggedMany = x => {
  switch x {
  | Bool(_) => use(1); use(num(1))
  | Num(_) => use(1); use(num(1))
  | Str(_) => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
let grouped_untaggedNull = x => {
  switch x {
  | Null => use(1); use(num(1))
  | _ => use(1); use(num(1))
  }
  use(0)
  num(0)
}
let grouped_untaggedAll = x => {
  switch x {
  | Null => use(1); use(num(1))
  | Bool(_) => use(1); use(num(1))
  | Num(_) => use(3); use(num(3))
  | Str(_) => use(4); use(num(4))
  | Arr(_) => use(5); use(num(5))
  }
  use(0)
  num(0)
}
let grouped_literalMixed = x => {
  switch x {
  | Auto => use(1); use(num(1))
  | Text(_) => use(1); use(num(1))
  | _ => use(3); use(num(3))
  }
  use(0)
  num(0)
}
let grouped_polyMany = x => {
  switch x {
  | #a => use(1); use(num(1))
  | #b => use(1); use(num(1))
  | #c => use(3); use(num(3))
  | _ => use(4); use(num(4))
  }
  use(0)
  num(0)
}
