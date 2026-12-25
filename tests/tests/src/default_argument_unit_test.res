open Mocha
open Test_utils

// A function whose result type is `unit` returns nothing, whatever the
// JavaScript function it calls returns: also with a default argument, and
// when `unit` is behind an abbreviation declared after the first value.
let plusSix = %raw(`x => x + 6`)
let isUndefined = (loc, value) => eq(loc, Obj.magic(value) === undefined, true)

module Submodule = {
  type t = unit
}

type top = unit
type parameter<'a> = unit
type constrained<'a> = unit constraint 'a = list<'b>

module Private: {
  type t = private unit
} = {
  type t = unit
}

module type Argument = {
  type t = unit
}

let submodule = (~x=1, k: int => Submodule.t) => k(x)
let same = (~x=1, k: int => top) => k(x)
let withParameter = (~x=1, k: int => parameter<int>) => k(x)
let withConstraint = (~x=1, k: int => constrained<list<int>>) => k(x)
let private_ = (~x=1, k: int => Private.t) => k(x)
let two = (~x=1, ~y=x + 1, k: int => top) => k(x + y)
let three = (~x=1, ~y=x + 1, ~z=y + 1, k: int => top) => k(x + y + z)

let int = (~x=1, k: int => int) => k(x)

module Functor = (X: Argument) => {
  let apply = (~x=1, k: int => X.t) => k(x)
}

module Applied = Functor({
  type t = unit
})

// An external applied where it is declared.
%%raw(`globalThis.addSix = x => x + 6;`)
type arrow = int => top
@val external returnsTop: int => top = "addSix"
@val external returnsSubmodule: int => Submodule.t = "addSix"
@val external behindArrow: arrow = "addSix"
let direct = x => returnsTop(x)
let directSubmodule = x => returnsSubmodule(x)
let directArrow = x => behindArrow(x)

describe(__MODULE__, () => {
  test("a default argument", () => {
    isUndefined(__LOC__, submodule(plusSix))
    isUndefined(__LOC__, same(plusSix))
    isUndefined(__LOC__, withParameter(plusSix))
    isUndefined(__LOC__, withConstraint(plusSix))
    isUndefined(__LOC__, private_(plusSix))
    isUndefined(__LOC__, Applied.apply(plusSix))
    eq(__LOC__, int(plusSix), 7)
  })
  test("two and three default arguments", () => {
    isUndefined(__LOC__, two(plusSix))
    isUndefined(__LOC__, two(~x=2, plusSix))
    isUndefined(__LOC__, three(plusSix))
  })
  test("an external", () => {
    isUndefined(__LOC__, direct(1))
    isUndefined(__LOC__, directSubmodule(1))
    isUndefined(__LOC__, directArrow(1))
    let value = returnsTop(1)
    isUndefined(__LOC__, value)
  })
})
