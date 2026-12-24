// Return position: every branch and default starts with a mapped statement.
open Shapes

// Two statements per branch.
let stringOne = x =>
  switch x {
  | "a" => use(1); num(1)
  | _ => use(2); num(2)
  }
let stringMany = x =>
  switch x {
  | "a" => use(1); num(1)
  | "b" => use(2); num(2)
  | "c" => use(3); num(3)
  | _ => use(4); num(4)
  }
let intOne = x =>
  switch x {
  | 1 => use(1); num(1)
  | _ => use(2); num(2)
  }
let intMany = x =>
  switch x {
  | 1 => use(1); num(1)
  | 2 => use(2); num(2)
  | 3 => use(3); num(3)
  | 7 => use(4); num(4)
  | _ => use(5); num(5)
  }
let constOne = x =>
  switch x {
  | Red => use(1); num(1)
  | _ => use(2); num(2)
  }
let constAll = x =>
  switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | Black => use(4); num(4)
  }
let constMany = x =>
  switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | _ => use(4); num(4)
  }
let blockOne = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
let blockTwo = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
let blockAll = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | Line(_) => use(3); num(3)
  | Dot(_) => use(4); num(4)
  }
let mixedConst = x =>
  switch x {
  | Empty => use(1); num(1)
  | _ => use(2); num(2)
  }
let mixedBlock = x =>
  switch x {
  | Leaf(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
let mixedBoth = x =>
  switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
let mixedAll = x =>
  switch x {
  | Empty => use(1); num(1)
  | Unknown => use(2); num(2)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => use(4); num(4)
  | Tree(_) => use(5); num(5)
  }
let pairAll = x =>
  switch x {
  | Nothing => use(1); num(1)
  | Just(_) => use(2); num(2)
  }
let untaggedOne = x =>
  switch x {
  | Bool(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
let untaggedMany = x =>
  switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => use(2); num(2)
  | Str(_) => use(3); num(3)
  | _ => use(4); num(4)
  }
let untaggedNull = x =>
  switch x {
  | Null => use(1); num(1)
  | _ => use(2); num(2)
  }
let untaggedAll = x =>
  switch x {
  | Null => use(1); num(1)
  | Bool(_) => use(2); num(2)
  | Num(_) => use(3); num(3)
  | Str(_) => use(4); num(4)
  | Arr(_) => use(5); num(5)
  }
let literalMixed = x =>
  switch x {
  | Auto => use(1); num(1)
  | Text(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
let polyMany = x =>
  switch x {
  | #a => use(1); num(1)
  | #b => use(2); num(2)
  | #c => use(3); num(3)
  | _ => use(4); num(4)
  }

// The first two branches are equal: a clause that falls through has a mapping too.
let grouped_stringOne = x =>
  switch x {
  | "a" => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_stringMany = x =>
  switch x {
  | "a" => use(1); num(1)
  | "b" => use(1); num(1)
  | "c" => use(3); num(3)
  | _ => use(4); num(4)
  }
let grouped_intOne = x =>
  switch x {
  | 1 => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_intMany = x =>
  switch x {
  | 1 => use(1); num(1)
  | 2 => use(1); num(1)
  | 3 => use(3); num(3)
  | 7 => use(4); num(4)
  | _ => use(5); num(5)
  }
let grouped_constOne = x =>
  switch x {
  | Red => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_constAll = x =>
  switch x {
  | Red => use(1); num(1)
  | Green => use(1); num(1)
  | Blue => use(3); num(3)
  | Black => use(4); num(4)
  }
let grouped_constMany = x =>
  switch x {
  | Red => use(1); num(1)
  | Green => use(1); num(1)
  | Blue => use(3); num(3)
  | _ => use(4); num(4)
  }
let grouped_blockOne = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_blockTwo = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
let grouped_blockAll = x =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(1); num(1)
  | Line(_) => use(3); num(3)
  | Dot(_) => use(4); num(4)
  }
let grouped_mixedConst = x =>
  switch x {
  | Empty => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_mixedBlock = x =>
  switch x {
  | Leaf(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_mixedBoth = x =>
  switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
let grouped_mixedAll = x =>
  switch x {
  | Empty => use(1); num(1)
  | Unknown => use(1); num(1)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => use(4); num(4)
  | Tree(_) => use(5); num(5)
  }
let grouped_pairAll = x =>
  switch x {
  | Nothing => use(1); num(1)
  | Just(_) => use(1); num(1)
  }
let grouped_untaggedOne = x =>
  switch x {
  | Bool(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_untaggedMany = x =>
  switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => use(1); num(1)
  | Str(_) => use(3); num(3)
  | _ => use(4); num(4)
  }
let grouped_untaggedNull = x =>
  switch x {
  | Null => use(1); num(1)
  | _ => use(1); num(1)
  }
let grouped_untaggedAll = x =>
  switch x {
  | Null => use(1); num(1)
  | Bool(_) => use(1); num(1)
  | Num(_) => use(3); num(3)
  | Str(_) => use(4); num(4)
  | Arr(_) => use(5); num(5)
  }
let grouped_literalMixed = x =>
  switch x {
  | Auto => use(1); num(1)
  | Text(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
let grouped_polyMany = x =>
  switch x {
  | #a => use(1); num(1)
  | #b => use(1); num(1)
  | #c => use(3); num(3)
  | _ => use(4); num(4)
  }
