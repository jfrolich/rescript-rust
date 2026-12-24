@as("a") @inline let a = 1
module type S = {
  @as("b") @warning("-101") @inline(1) let b: @as("type") int
  @inline("c") @string let c: string
}
@as("d") @inline let d = [1]
