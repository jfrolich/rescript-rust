// The warning attributes of a pattern hold for it and for the patterns after it, up to the
// end of the whole pattern, of the side of an or-pattern, or of the record it is in. Every `loud` and every `2` has
// a warning, every `quiet` and every `1` has none.
@deprecated("use int") type old = int
type r = {a: option<int>, b: option<int>}

let @ppwarning("a let") a = 1
let f = (@ppwarning("a parameter") _) => 1

let parameter = (@warning("-3") (quiet: old), (loud: old)) => quiet + loud
let labelled = (@warning("-3") ~quiet: old, ~loud: old) => quiet + loud

// The outer attributes are applied first, and a bad payload is told twice.
let twice = (@ppwarning("outer") (@ppwarning("inner") _)) => 1
let bad = (@warning(3) _) => 1

let cases = x =>
  switch x {
  | @warning("-3") Some((1: old)) => 1
  | Some((2: old)) => 2
  | @ppwarning("a case") _ => 3
  }

let nested = x =>
  switch x {
  | ((loud: old), @warning("-3") (quiet: old), (quieter: old)) => loud + quiet + quieter
  }

let either = x =>
  switch x {
  | @warning("-3") Some((1: old)) | Some((2: old)) => 1
  | _ => 2
  }

let alias = x =>
  switch x {
  | @warning("-3") (Some((1: old)) as y) => y
  | y => y
  }

let field = x =>
  switch x {
  | {a: @warning("-3") Some((1: old)), b: Some((1: old))} => 1
  | _ => 2
  }

let caught = x =>
  try x() catch {
  | @ppwarning("a catch") Not_found => 1
  | _ => 2
  }

let inside = x => {
  let ((loud: old), @warning("-3") (quiet: old), (quieter: old)) = x
  let louder: old = 2
  loud + quiet + quieter + louder
}

type box<'a> = {value: 'a}
type pair<'a, 'b> = {first: 'a, second: 'b}
let record = x =>
  switch x {
  | ({value: @warning("-3") (quiet: old)}, (loud: old)) => quiet + loud
  }
let records = x =>
  switch x {
  | {first: {first: @warning("-3") (quiet: old), second: (quieter: old)}, second: (loud: old)} =>
    quiet + quieter + loud
  }
let recordOfItsOwn = x =>
  switch x {
  | (@warning("-3") {value: (quiet: old)}, (quieter: old)) => quiet + quieter
  }
let recordTurnedOn = x =>
  switch x {
  | (@warning("-3") _, {value: @warning("+3") (loud: old)}, (quiet: old)) => loud + quiet
  }

@@warning("-3")
let off = (quiet: old) => quiet
let on = ((quiet: old, @warning("+3") (loud: old), louder: old), quieter: old) =>
  quiet + loud + louder + quieter
let last = (@warning("+3") @warning("-3") (loud: old)) => loud
