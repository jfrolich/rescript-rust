// In the second pattern `a` is `int` already: the first one says so.
type rec eq<_, _> = Refl: eq<'a, 'a>
type ints<'p> = array<'p> constraint 'p = int
let count = (type a, e: eq<a, int>, xs: ints<int>) => {
  let n = switch (e, xs) {
  | (Refl, (xs: ints<a>)) => Array.length(xs)
  }
  n
}
