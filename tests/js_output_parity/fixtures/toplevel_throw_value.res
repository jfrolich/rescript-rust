// What follows a declaration that throws at the top level is dropped, the
// effect of the last statement included.
@val external ext: int => int = "ext"
@val external w: 'a => unit = "w"

let before = ext(1)
let x: int = throw(Not_found)
let a = {
  let a = ext(5)
  w(a)
  a + 1
}
w(x)
