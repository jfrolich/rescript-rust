@deprecated("t") type old = int
@module("./x") external f: old => int = "f"
@warning("-3") @module("./x") external g: old => int = "g"
module M = {
  @module("./x") external h: old = "h"
}
let i = () => {
  module N = {
    @module("./x") @new external j: unit => old = "J"
  }
  N.j()
}
