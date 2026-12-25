open Mocha
open Test_utils

module Left = {
  include Same_shape_left.Sub.W
}
module Right = {
  include Same_shape_right.Sub.W
}

describe(__MODULE__, () => {
  test("each unit keeps its own modules", () =>
    eq(
      __LOC__,
      (Same_shape_left.Sub.W.left, Same_shape_right.Sub.W.right, Left.left, Right.right),
      ("left", "right", "left", "right"),
    )
  )
  test("one signature held twice", () => eq(__LOC__, Module_shared_signature.all, ("x", "x", "k")))
})
