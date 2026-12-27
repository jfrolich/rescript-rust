// Of nested attributes on a parameter the inner ones are printed first.
let inner = (@a (@b x)) => x
let two = (@a (@b x), y) => x
let written = (@a @b x, @c (@d @e _)) => x
let three = (@a (@b (@c x))) => x
let tuple = (@a (@b (x, y))) => x
let typed = (@a (@b (x: int))) => x
let unit = (@a (@b ())) => 1
let record = async (@a (@b {x, y})) => x

// Not those of an alias, a labelled parameter or a case.
let alias = (@a (@b x) as y) => y
let labelled = (@a ~x as (@b @c {y})) => y
let defaulted = (@a ~x=1, @b (@c z)) => x
let case = x =>
  switch x {
  | @a (@b Some(@c (@d _))) => 1
  | @a (@b (None | Some(_))) => 2
  }
