// The clash is that of the last branch, not of the whole ternary.
type rec eq<_, _> = Refl: eq<'a, 'a>
type one<'x> = One('x)
let f = (type a, Refl: eq<int, a>, y: a, z) => (One(true ? z : y): one<int>)
