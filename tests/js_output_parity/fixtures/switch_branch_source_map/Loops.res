// Return position of a tail-recursive function, compiled to a loop.
open Shapes

// Every second branch is the jump.
let rec stringOne = (x, i) =>
  switch x {
  | "a" => use(1); num(1)
  | _ => stringOne(x, i + 2)
  }
let rec stringMany = (x, i) =>
  switch x {
  | "a" => use(1); num(1)
  | "b" => stringMany(x, i + 2)
  | "c" => use(3); num(3)
  | _ => stringMany(x, i + 4)
  }
let rec intOne = (x, i) =>
  switch x {
  | 1 => use(1); num(1)
  | _ => intOne(x, i + 2)
  }
let rec intMany = (x, i) =>
  switch x {
  | 1 => use(1); num(1)
  | 2 => intMany(x, i + 2)
  | 3 => use(3); num(3)
  | 7 => intMany(x, i + 4)
  | _ => use(5); num(5)
  }
let rec constOne = (x, i) =>
  switch x {
  | Red => use(1); num(1)
  | _ => constOne(x, i + 2)
  }
let rec constAll = (x, i) =>
  switch x {
  | Red => use(1); num(1)
  | Green => constAll(x, i + 2)
  | Blue => use(3); num(3)
  | Black => constAll(x, i + 4)
  }
let rec constMany = (x, i) =>
  switch x {
  | Red => use(1); num(1)
  | Green => constMany(x, i + 2)
  | Blue => use(3); num(3)
  | _ => constMany(x, i + 4)
  }
let rec blockOne = (x, i) =>
  switch x {
  | Circle(_) => use(1); num(1)
  | _ => blockOne(x, i + 2)
  }
let rec blockTwo = (x, i) =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => blockTwo(x, i + 2)
  | _ => use(3); num(3)
  }
let rec blockAll = (x, i) =>
  switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => blockAll(x, i + 2)
  | Line(_) => use(3); num(3)
  | Dot(_) => blockAll(x, i + 4)
  }
let rec mixedConst = (x, i) =>
  switch x {
  | Empty => use(1); num(1)
  | _ => mixedConst(x, i + 2)
  }
let rec mixedBlock = (x, i) =>
  switch x {
  | Leaf(_) => use(1); num(1)
  | _ => mixedBlock(x, i + 2)
  }
let rec mixedBoth = (x, i) =>
  switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => mixedBoth(x, i + 2)
  | _ => use(3); num(3)
  }
let rec mixedAll = (x, i) =>
  switch x {
  | Empty => use(1); num(1)
  | Unknown => mixedAll(x, i + 2)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => mixedAll(x, i + 4)
  | Tree(_) => use(5); num(5)
  }
let rec pairAll = (x, i) =>
  switch x {
  | Nothing => use(1); num(1)
  | Just(_) => pairAll(x, i + 2)
  }
let rec untaggedOne = (x, i) =>
  switch x {
  | Bool(_) => use(1); num(1)
  | _ => untaggedOne(x, i + 2)
  }
let rec untaggedMany = (x, i) =>
  switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => untaggedMany(x, i + 2)
  | Str(_) => use(3); num(3)
  | _ => untaggedMany(x, i + 4)
  }
let rec untaggedNull = (x, i) =>
  switch x {
  | Null => use(1); num(1)
  | _ => untaggedNull(x, i + 2)
  }
let rec untaggedAll = (x, i) =>
  switch x {
  | Null => use(1); num(1)
  | Bool(_) => untaggedAll(x, i + 2)
  | Num(_) => use(3); num(3)
  | Str(_) => untaggedAll(x, i + 4)
  | Arr(_) => use(5); num(5)
  }
let rec literalMixed = (x, i) =>
  switch x {
  | Auto => use(1); num(1)
  | Text(_) => literalMixed(x, i + 2)
  | _ => use(3); num(3)
  }
let rec polyMany = (x, i) =>
  switch x {
  | #a => use(1); num(1)
  | #b => polyMany(x, i + 2)
  | #c => use(3); num(3)
  | _ => polyMany(x, i + 4)
  }
