// Assignments to an item of a literal. The variable the literal was built
// from keeps its value; so does every other variable.
type pair = {a: int, b: int}
@set_index external setItem: (array<int>, int, int) => unit = ""
@set_index external setNested: (array<array<int>>, int, array<int>) => unit = ""
@set_index external setTuple: ((int, int), int, int) => unit = ""
@get_index external getTuple: ((int, int), int) => int = ""
@set external setA: (pair, int) => unit = "a"
@set external setHead: (list<int>, int) => unit = "hd"
@val external see: 'a => unit = "see"
@val external num: unit => int = "num"

let checked = x => {
  Array.set([x], 0, 2)
  x
}
let unchecked = (x, y) => {
  Array.setUnsafe([x, y], 1, 7)
  (x, y)
}
let external_ = x => {
  setItem([x], 0, 2)
  x
}
let constant = () => {
  setItem([1], 0, 2)
  1
}
let nested = x => {
  Array.setUnsafe(Array.getUnsafe([[x]], 0), 0, 3)
  setNested([[x]], 0, [4])
  x
}
let tuple = x => {
  setTuple((x, 1), 0, 5)
  x
}
let record = x => {
  setA({a: x, b: 1}, 3)
  x
}
let update = l => Array.setUnsafe(l, 0, 9)
let inlined = x => {
  update([x])
  x
}

// The literal is bound to a variable.
let bound = x => {
  let t = (x, 1)
  setTuple(t, 0, 5)
  (x, t)
}
let boundConstant = x => {
  let t = (x, 1)
  setTuple(t, 1, getTuple(t, 0))
  t
}
let boundComputed = () => {
  let t = (num(), num())
  see(t)
  setTuple(t, 0, 5)
  t
}
let boundRead = x => {
  let t = (x, 1)
  setTuple(t, 0, 5)
  (getTuple(t, 0), getTuple(t, 1), x)
}
let boundReadBefore = x => {
  let t = (x, 1)
  for _ in 1 to 2 {
    see(getTuple(t, 0))
    setTuple(t, 0, 5)
  }
  x
}
