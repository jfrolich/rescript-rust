module type Element = {type t}

// The constraint of a parameter names a type the functor's result declares.
module Fixed = (X: {}) => {
  type key = string
  type cell<'a> = {value: 'a} constraint 'a = key
  type choice<'a> = Chosen('a) | Missing constraint 'a = key
  type wrapped<'a> = {inner: option<'a>, cell: cell<'a>} constraint 'a = key
  let make = (value): cell<key> => {value: value}
}

module Of = (X: Element) => {
  type keys = array<X.t>
  type cell<'a, 'b> = {first: 'a, second: 'b} constraint 'a = keys
  type choice<'a> = Chosen('a) | Missing constraint 'a = keys
  type hidden<'a> constraint 'a = keys
}

module Pair = (X: Element, Y: Element) => {
  type both = (X.t, Y.t)
  type cell<'a> = {both: 'a} constraint 'a = both
}

module Empty = {}
module Int = {type t = int}
module String = {type t = string}

module N = Fixed(Empty)
module O = Of(Int)
module P = Pair(Int, String)
module Q = N
module Included = {
  include Fixed(Empty)
}

let direct: N.cell<string> = {value: "direct"}
let named: N.cell<N.key> = {value: "named"}
let made = N.make("made")
let read = (cell: N.cell<_>) => cell.value
let same = (a: N.cell<string>, b: N.cell<N.key>) => a.value === b.value
let chosen: N.choice<string> = Chosen("chosen")
let wrapped: N.wrapped<string> = {inner: Some("inner"), cell: direct}
let aliased: Q.cell<string> = direct
let included: Included.cell<string> = {value: "included"}
let keys: O.cell<array<int>, bool> = {first: [1, 2], second: true}
let pick = (choice: O.choice<_>) =>
  switch choice {
  | Chosen(keys) => keys
  | Missing => []
  }
let picked = pick(Chosen([3]))
external hidden: O.hidden<array<int>> = "hidden"
let hiddens = (x: O.hidden<O.keys>) => [x, hidden]
let both: P.cell<(int, string)> = {both: (1, "one")}

let results = (read(named), same(direct, made), chosen, wrapped, aliased, included, keys, picked, both)
