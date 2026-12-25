open Mocha
open Test_utils

// The expected type picks the constructor or field, also when it is a type a
// GADT constructor equates, or an abbreviation that stands for its parameter.
type rec eq<_, _> = Refl: eq<'a, 'a>
type id<'a> = 'a
type twice<'a> = id<id<'a>>
type item<'a> = 'b constraint 'a = array<'b>
type first = A | B
type point = {x: int}
type second = B | A(int)
type later = {x: string, z: int}

let constructor = (type b, w: eq<b, first>): b =>
  switch w {
  | Refl => A
  }

let field = (type b, w: eq<b, point>, y: b) =>
  switch w {
  | Refl => y.x
  }

let pattern = (type b, w: eq<b, first>, y: b) =>
  switch w {
  | Refl =>
    switch y {
    | A => 1
    | B => 2
    }
  }

let samePattern = (type b, w: eq<b, point>, y: b) =>
  switch (w, y) {
  | (Refl, {x}) => x
  }

let parameter = (y: id<id<first>>): id<point> =>
  switch y {
  | A => {x: 1}
  | B => {x: 2}
  }

let parameterField = (y: id<id<point>>) => y.x

let passedOn = (y: twice<first>): item<array<point>> =>
  switch y {
  | A => {x: 1}
  | B => {x: 2}
  }

let passedOnField = (y: twice<item<array<point>>>) => y.x

describe(__MODULE__, () => {
  test("a type equated by a GADT constructor", () => {
    eq(__LOC__, pattern(Refl, constructor(Refl)), 1)
    eq(__LOC__, field(Refl, {x: 3}), 3)
    eq(__LOC__, samePattern(Refl, {x: 4}), 4)
  })
  test("an abbreviation for its parameter", () => {
    eq(__LOC__, parameterField(parameter(B)), 2)
    eq(__LOC__, passedOnField(passedOn(B)), 2)
  })
})
