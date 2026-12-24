// The bound a loop keeps is named after the loop variable as written, so a
// name JavaScript reserves gets `$$` and the name of its bound does not.
@val external bound: unit => int = "bound"
@val external use: int => unit = "use"

let keyword = () =>
  for default in 0 to bound() {
    use(default)
  }
let global = () =>
  for document in bound() downto bound() {
    use(document)
  }
let quoted = () =>
  for \"a-b" in 0 to bound() {
    use(\"a-b")
  }
let twice = () => {
  for window in 0 to bound() {
    use(window)
  }
  for window in 0 to bound() {
    use(window)
  }
}
let taken = () =>
  for name in 0 to bound() - 1 {
    let name_finish = bound()
    use(name + name_finish)
  }
let plain = () =>
  for i in 0 to bound() {
    use(i)
  }
