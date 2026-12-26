// `Oth` comes from `Alpha`, which numbers its identifiers from the same start as
// `Beta`. The values in `Alpha` give `R.e` the number of an `e` of `Beta`: the
// two may not become one type. Here `Al.In.a` is an array of the outer `e`.
module V: {module R: {type e = Red | Green
type a = array<e>
module W: {module In: {type e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e
let w: a}}
module Al: {module In: {type a = array<e>
let v: e
let w: a
type e = W.In.e = @as("g") Red | @as("r") Green}}
module Bl: {module In: {type e = W.In.e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e
let w: a}}}} = Beta.M
