// A value found by an open has its type by the module that is opened.
let one = {
  open Lib.B
  v
}
let two = {
  open Lib.W.C
  f
}
let three = {
  open Mid.D
  [v]
}
let four = {
  module E = Mid.D
  open E
  v.o
}
let _: string = (() => (one, two, three, four))()
