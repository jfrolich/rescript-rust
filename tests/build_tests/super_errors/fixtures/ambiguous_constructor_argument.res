// The clash is at the argument, not at the whole constructor.
type rec eq<_, _> = Refl: eq<'a, 'a>
type two<'x> = Two('x, 'x)
let f = (type a, Refl: eq<a, int>, x: int, y: a, z) => (Two(z, y): two<int>)
