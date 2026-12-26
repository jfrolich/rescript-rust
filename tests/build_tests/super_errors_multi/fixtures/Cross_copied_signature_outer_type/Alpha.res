let q0 = 0
let q1 = 1
let q2 = 2
let q3 = 3
let q4 = 4
let q5 = 5
let q6 = 6
let q7 = 7
module Oth = {
type e = Red | Green
type a = array<e>
module W = {
module In = {type e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e = Red
let w: a = [Red]}}
module Al = W
module Bl = Al
}
module Ali = Oth
module Fn = (X: {let x: int}) => {
type e = Red | Green
type a = array<e>
module W = {
module In = {type e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e = Red
let w: a = [Red]}}
module Al = W
module Bl = Al
}
module App = Fn({let x = 1})
module type S = module type of Oth
let p: module(S) = module(Oth)
module type Mt = {
type e = Red | Green
module W: {module In: {type e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e
let w: a}}
module Bl: {module In: {type e = @as("g") Red | @as("r") Green
type a = array<e>
let v: e
let w: a}}}
