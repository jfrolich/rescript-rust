// The first `Refl` makes 'z hold itself; the second one meets that.
type rec eq<_, _> = Refl: eq<'a, 'a>

let f = (y: eq<'z, option<'z>>) =>
  switch y {
  | x => 0
  | Refl => 1
  | Refl => 2
  }
