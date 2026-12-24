@val external see: string => unit = "see"
see("Lazily")
let other = 2
module Sub = {
  let f = x => x + 1
}
