@deprecated("t") type old = int
@warning("-3") @val external f: @warning("+3") old => old = "f"
module type S = {
  @warning("-3") let g: @warning("+3") old => old
  let h: array<@warning("-3") old>
}
@warning("-3") type o = {"a": old, @warning("+3") "b": old}
@warning("-3") type v = [#A(old) | @warning("+3") #B(old)]
type p = @ppwarning("a type") int
let i = (x: @warning(1) int): @warning("-3") old => x
