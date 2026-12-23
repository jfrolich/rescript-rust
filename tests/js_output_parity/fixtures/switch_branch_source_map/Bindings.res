// Value position: the branches assign the declared result.
open Shapes

// A declared result.
let stringOne = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let stringMany = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | "b" => use(2); num(2)
  | "c" => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let intOne = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let intMany = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | 2 => use(2); num(2)
  | 3 => use(3); num(3)
  | 7 => use(4); num(4)
  | _ => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let constOne = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let constAll = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | Black => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let constMany = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let blockOne = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let blockTwo = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let blockAll = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | Line(_) => use(3); num(3)
  | Dot(_) => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let mixedConst = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let mixedBlock = x => {
  let y = switch x {
  | Leaf(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let mixedBoth = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let mixedAll = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Unknown => use(2); num(2)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => use(4); num(4)
  | Tree(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let pairAll = x => {
  let y = switch x {
  | Nothing => use(1); num(1)
  | Just(_) => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let untaggedOne = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let untaggedMany = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => use(2); num(2)
  | Str(_) => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let untaggedNull = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | _ => use(2); num(2)
  }
  use(y)
  use(y)
  num(y)
}
let untaggedAll = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | Bool(_) => use(2); num(2)
  | Num(_) => use(3); num(3)
  | Str(_) => use(4); num(4)
  | Arr(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let literalMixed = x => {
  let y = switch x {
  | Auto => use(1); num(1)
  | Text(_) => use(2); num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let polyMany = x => {
  let y = switch x {
  | #a => use(1); num(1)
  | #b => use(2); num(2)
  | #c => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}

// Equal branches.
let grouped_stringOne = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_stringMany = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | "b" => use(1); num(1)
  | "c" => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_intOne = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_intMany = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | 2 => use(1); num(1)
  | 3 => use(3); num(3)
  | 7 => use(4); num(4)
  | _ => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_constOne = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_constAll = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => use(1); num(1)
  | Blue => use(3); num(3)
  | Black => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_constMany = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => use(1); num(1)
  | Blue => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_blockOne = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_blockTwo = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_blockAll = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(1); num(1)
  | Line(_) => use(3); num(3)
  | Dot(_) => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_mixedConst = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_mixedBlock = x => {
  let y = switch x {
  | Leaf(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_mixedBoth = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_mixedAll = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Unknown => use(1); num(1)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => use(4); num(4)
  | Tree(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_pairAll = x => {
  let y = switch x {
  | Nothing => use(1); num(1)
  | Just(_) => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_untaggedOne = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_untaggedMany = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => use(1); num(1)
  | Str(_) => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_untaggedNull = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | _ => use(1); num(1)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_untaggedAll = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | Bool(_) => use(1); num(1)
  | Num(_) => use(3); num(3)
  | Str(_) => use(4); num(4)
  | Arr(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_literalMixed = x => {
  let y = switch x {
  | Auto => use(1); num(1)
  | Text(_) => use(1); num(1)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let grouped_polyMany = x => {
  let y = switch x {
  | #a => use(1); num(1)
  | #b => use(1); num(1)
  | #c => use(3); num(3)
  | _ => use(4); num(4)
  }
  use(y)
  use(y)
  num(y)
}

// Every second branch is one assignment, whose statement is mapped.
let single_stringOne = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_stringMany = x => {
  let y = switch x {
  | "a" => use(1); num(1)
  | "b" => num(2)
  | "c" => use(3); num(3)
  | _ => num(4)
  }
  use(y)
  use(y)
  num(y)
}
let single_intOne = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_intMany = x => {
  let y = switch x {
  | 1 => use(1); num(1)
  | 2 => num(2)
  | 3 => use(3); num(3)
  | 7 => num(4)
  | _ => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let single_constOne = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_constAll = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => num(2)
  | Blue => use(3); num(3)
  | Black => num(4)
  }
  use(y)
  use(y)
  num(y)
}
let single_constMany = x => {
  let y = switch x {
  | Red => use(1); num(1)
  | Green => num(2)
  | Blue => use(3); num(3)
  | _ => num(4)
  }
  use(y)
  use(y)
  num(y)
}
let single_blockOne = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_blockTwo = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let single_blockAll = x => {
  let y = switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => num(2)
  | Line(_) => use(3); num(3)
  | Dot(_) => num(4)
  }
  use(y)
  use(y)
  num(y)
}
let single_mixedConst = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_mixedBlock = x => {
  let y = switch x {
  | Leaf(_) => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_mixedBoth = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let single_mixedAll = x => {
  let y = switch x {
  | Empty => use(1); num(1)
  | Unknown => num(2)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => num(4)
  | Tree(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let single_pairAll = x => {
  let y = switch x {
  | Nothing => use(1); num(1)
  | Just(_) => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_untaggedOne = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_untaggedMany = x => {
  let y = switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => num(2)
  | Str(_) => use(3); num(3)
  | _ => num(4)
  }
  use(y)
  use(y)
  num(y)
}
let single_untaggedNull = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | _ => num(2)
  }
  use(y)
  use(y)
  num(y)
}
let single_untaggedAll = x => {
  let y = switch x {
  | Null => use(1); num(1)
  | Bool(_) => num(2)
  | Num(_) => use(3); num(3)
  | Str(_) => num(4)
  | Arr(_) => use(5); num(5)
  }
  use(y)
  use(y)
  num(y)
}
let single_literalMixed = x => {
  let y = switch x {
  | Auto => use(1); num(1)
  | Text(_) => num(2)
  | _ => use(3); num(3)
  }
  use(y)
  use(y)
  num(y)
}
let single_polyMany = x => {
  let y = switch x {
  | #a => use(1); num(1)
  | #b => num(2)
  | #c => use(3); num(3)
  | _ => num(4)
  }
  use(y)
  use(y)
  num(y)
}

// A result inside an expression.
let value_stringOne = x => num(num(0) + switch x {
  | "a" => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_stringMany = x => num(num(0) + switch x {
  | "a" => use(1); num(1)
  | "b" => use(2); num(2)
  | "c" => use(3); num(3)
  | _ => use(4); num(4)
  })
let value_intOne = x => num(num(0) + switch x {
  | 1 => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_intMany = x => num(num(0) + switch x {
  | 1 => use(1); num(1)
  | 2 => use(2); num(2)
  | 3 => use(3); num(3)
  | 7 => use(4); num(4)
  | _ => use(5); num(5)
  })
let value_constOne = x => num(num(0) + switch x {
  | Red => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_constAll = x => num(num(0) + switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | Black => use(4); num(4)
  })
let value_constMany = x => num(num(0) + switch x {
  | Red => use(1); num(1)
  | Green => use(2); num(2)
  | Blue => use(3); num(3)
  | _ => use(4); num(4)
  })
let value_blockOne = x => num(num(0) + switch x {
  | Circle(_) => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_blockTwo = x => num(num(0) + switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | _ => use(3); num(3)
  })
let value_blockAll = x => num(num(0) + switch x {
  | Circle(_) => use(1); num(1)
  | Square(_) => use(2); num(2)
  | Line(_) => use(3); num(3)
  | Dot(_) => use(4); num(4)
  })
let value_mixedConst = x => num(num(0) + switch x {
  | Empty => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_mixedBlock = x => num(num(0) + switch x {
  | Leaf(_) => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_mixedBoth = x => num(num(0) + switch x {
  | Empty => use(1); num(1)
  | Leaf(_) => use(2); num(2)
  | _ => use(3); num(3)
  })
let value_mixedAll = x => num(num(0) + switch x {
  | Empty => use(1); num(1)
  | Unknown => use(2); num(2)
  | Leaf(_) => use(3); num(3)
  | Pair(_) => use(4); num(4)
  | Tree(_) => use(5); num(5)
  })
let value_pairAll = x => num(num(0) + switch x {
  | Nothing => use(1); num(1)
  | Just(_) => use(2); num(2)
  })
let value_untaggedOne = x => num(num(0) + switch x {
  | Bool(_) => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_untaggedMany = x => num(num(0) + switch x {
  | Bool(_) => use(1); num(1)
  | Num(_) => use(2); num(2)
  | Str(_) => use(3); num(3)
  | _ => use(4); num(4)
  })
let value_untaggedNull = x => num(num(0) + switch x {
  | Null => use(1); num(1)
  | _ => use(2); num(2)
  })
let value_untaggedAll = x => num(num(0) + switch x {
  | Null => use(1); num(1)
  | Bool(_) => use(2); num(2)
  | Num(_) => use(3); num(3)
  | Str(_) => use(4); num(4)
  | Arr(_) => use(5); num(5)
  })
let value_literalMixed = x => num(num(0) + switch x {
  | Auto => use(1); num(1)
  | Text(_) => use(2); num(2)
  | _ => use(3); num(3)
  })
let value_polyMany = x => num(num(0) + switch x {
  | #a => use(1); num(1)
  | #b => use(2); num(2)
  | #c => use(3); num(3)
  | _ => use(4); num(4)
  })
