open Mocha
open Test_utils

// Each use of the rest is typed for itself: one can have the type that a GADT
// case gives its field, the next one the type outside of the case.
type rec eq<_, _> = Refl: eq<'a, 'a>
type pair<'a, 'b> = {left: 'a, right: 'b}
type right<'b> = {right: 'b}

let onArgument = (type b, e: eq<b, string>, x: pair<int, b>) =>
  switch e {
  | Refl =>
    let {left: _, ...right<b> as rest} = x
    (rest.right, rest.right ++ "!")
  }
let onRecord = (type r, e: eq<r, pair<int, string>>, x: r) =>
  switch e {
  | Refl =>
    let {left, ...right<string> as rest} = x
    (left, rest.right ++ "!")
  }
let onBoth = (type b r, e: eq<b, string>, g: eq<r, pair<int, b>>, x: r) =>
  switch (e, g) {
  | (Refl, Refl) =>
    let {left: _, ...right<b> as rest} = x
    rest.right ++ "!"
  }

describe(__MODULE__, () => {
  test("the rest of a record in a GADT case", () => {
    eq(__LOC__, onArgument(Refl, {left: 1, right: "a"}), ("a", "a!"))
    eq(__LOC__, onRecord(Refl, {left: 2, right: "b"}), (2, "b!"))
    eq(__LOC__, onBoth(Refl, Refl, {left: 3, right: "c"}), "c!")
  })
})
