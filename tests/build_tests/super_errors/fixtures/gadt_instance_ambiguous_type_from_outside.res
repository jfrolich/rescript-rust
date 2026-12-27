// `x` ties `a` to a level outside the match and `e2` ties it to `int`: in one
// match the third `Refl` expands `a` below the level of its equation.
type rec eq<_, _> = Refl: eq<'a, 'a>
external mk: (eq<'x, 'y>, 'x, 'y) => unit = "mk"
let f = (type a, e0, e1: eq<a, int>, e2, x, va: a, vs: int) => {
  mk(e0, x, va)
  mk(e2, x, vs)
  switch (e0, e1, e2) {
  | (Refl, Refl, Refl) => 1
  }
}
