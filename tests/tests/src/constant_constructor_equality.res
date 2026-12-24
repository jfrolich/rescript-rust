// Two constant constructors compare by the values they stand for.
type letter = A | B | C
type number = | @as(1) One | @as(2) Two

let different = A == B
let same = A == A
let notEqual = A != B
let numbers = One == Two
let inFunction = () => B == C
let ordered = A < B
let ofVariable = (letter: letter) => letter == A
