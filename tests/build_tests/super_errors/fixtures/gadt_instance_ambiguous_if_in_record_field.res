// The clash is that of the last branch, not of the whole `if`.
type rec eq<_, _> = Refl: eq<'a, 'a>
type box<'x> = {v: 'x}
let f = (type a, Refl: eq<int, a>, y: a, z) => ({v: if true {z} else {y}}: box<int>)
