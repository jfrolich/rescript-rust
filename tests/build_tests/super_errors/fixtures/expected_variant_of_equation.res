// The type of `y` is `mine` in this case, so `Other` is looked for there.
type rec eq<_, _> = Refl: eq<'a, 'a>
type mine = One | Two
type other = One | Other

let f = (type b, w: eq<b, mine>, y: b) =>
  switch w {
  | Refl =>
    switch y {
    | Other => 0
    | _ => 1
    }
  }
