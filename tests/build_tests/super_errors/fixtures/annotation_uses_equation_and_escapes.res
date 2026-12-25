// The annotation is well formed only under the equation of `Refl`, so the
// type of `x` may not leave it.
type rec eq<_, _> = Refl: eq<'a, 'a>
type ints<'p> = array<'p> constraint 'p = int
let f = (type a, (Refl, (x: ints<a>)): (eq<a, int>, ints<int>)) => x
