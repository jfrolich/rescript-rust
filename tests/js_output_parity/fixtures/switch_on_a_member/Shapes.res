@val external f: int => int = "f"
type t = Empty | Unknown | Circle(int) | Square({side: int})
@unboxed type untagged = | @as(null) Null | Text(string) | Number(float)
let shape = f(1) == 1 ? Empty : Circle(f(2))
let other = f(1) == 2 ? Unknown : Square({side: f(2)})
let untagged = f(1) == 1 ? Null : Text("a")
module Nested = {
  let shape = f(3) == 1 ? Empty : Square({side: f(4)})
}
