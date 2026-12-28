// The same equations as in gadt_instance_ambiguous_type_from_outside, one match each.
type rec eq<_, _> = Refl: eq<'a, 'a>
external mk: (eq<'x, 'y>, 'x, 'y) => unit = "mk"
let f = (type a, e0, e1: eq<a, int>, e2, x, va: a, vs: int) => {
  mk(e0, x, va)
  mk(e2, x, vs)
  switch e0 {
  | Refl =>
    switch e1 {
    | Refl =>
      switch e2 {
      | Refl => 1
      }
    }
  }
}
