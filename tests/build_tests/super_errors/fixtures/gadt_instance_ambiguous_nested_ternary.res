// The clash is that of the last branch of the inner ternary.
type rec eq<_, _> = Refl: eq<'a, 'a>
let f = (type a, Refl: eq<int, a>, y: a, z): int => true ? (true ? z : y) : 1
