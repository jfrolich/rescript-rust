// What Aliased names of another unit.
@genType type t = A | B(int)
@genType type u<'x, 'y> = {x: 'x, y: 'y}
type mine = int
module N = {
  @genType type d<'z> = array<'z>
  module Deep = {
    @genType type t = {deep: d<mine>}
    let one = {deep: [1]}
  }
}
let same: u<mine, mine> = {x: 1, y: 2}
