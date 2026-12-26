// `module_type_of_numbering_copy.res` numbers its identifiers from the same
// start as this file. The six values give `Oth.e` the number that an `e` of
// the copy got there.
let p0 = 0
let p1 = 1
let p2 = 2
let p3 = 3
let p4 = 4
let p5 = 5
module Oth = {
  type e = Red | Green
  type a = array<e>
  module W = {
    module In = {
      type e = Blue | Black
      type a = array<e>
      let v = Blue
    }
  }
  module Al = W
  module Bl = Al
}
