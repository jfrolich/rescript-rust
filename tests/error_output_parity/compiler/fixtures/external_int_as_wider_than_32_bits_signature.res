// The two externals print the same argument, and are not the same: the integer
// keeps its 63 bits in the description of the external.
module M: {
  @val external e: (@as(4294967296) _, int) => int = "e"
} = {
  @val external e: (@as(0) _, int) => int = "e"
}
