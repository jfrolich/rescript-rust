// error-output-parity: a value's attributes scope the unused value warning of its signature.
let f = () => {
  module M: {
    @warning("-32") let hidden: int
    let shown: int
  } = {
    let hidden = 1
    let shown = 2
  }
  1
}
