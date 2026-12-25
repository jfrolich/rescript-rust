type rec eq<_, _> = Refl: eq<'a, 'a>
type pair<'a, 'b> = {left: 'a, right: 'b}
type right<'b> = {right: 'b}

let f = (type b, e: eq<b, string>, x: pair<int, b>) =>
  switch e {
  | Refl =>
    let {left: _, ...right<b> as rest} = x
    [rest.right, "s"]
  }
