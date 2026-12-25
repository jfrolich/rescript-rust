// A `switch` on a known inline record keeps the arms of the other constructors.
// Those read the element at the position the field has in their own type.
@val external ext: 'a => int = "ext"
type v =
  | A({x: int, y: int})
  | B({y: int, x: int, z?: int})
  | C(int)
let local = x => {
  let v = A({x, y: 2})
  switch v {
  | A({y}) => y
  | B({y}) => y * 2
  | C(n) => n
  }
}
let both = x => {
  let v = B({x, y: 2})
  switch v {
  | A({y, x}) => y - x
  | B({y, x}) => y * 2 + x
  | C(n) => n
  }
}
let named = x => {
  let param = A({x: ext(1), y: ext(2)})
  switch param {
  | A({y}) => y
  | B({y, ?z}) => ext((y, z, x))
  | C(n) => n
  }
}
let constant = A({x: 10, y: 20})
let ofConstant = () =>
  switch constant {
  | A({y}) => y
  | B({y}) => y * 2
  | C(n) => n
  }
