// The members that UnusedMembers reads for nothing.
@val external num: unit => int = "num"
let pair = (1, 2)
let one = 1
let v = num()
module A = {
  let w = num()
  let pair = (3, 4)
  module B = {
    let make = num()
    let x = num()
  }
}
