// error-output-parity: a fatal warning of the built-in PPX does not hide the warnings of the type checker
@as("x") let z = 1
@val external f: @string [#a | #b] => unit = "f"
let g = () => {
  let unused = 1
  2
}
