// A name that JavaScript reserves is escaped, whether it is a keyword, a word
// of strict mode or a global.
let names = () => {
  let \"let" = Math.random()
  let \"static" = \"let" +. 1.
  let \"yield" = \"static" +. 1.
  let \"await" = \"yield" +. 1.
  let \"class" = \"await" +. 1.
  let \"eval" = \"class" +. 1.
  let \"Map" = \"eval" +. 1.
  (\"let", \"static", \"yield", \"await", \"class", \"eval", \"Map")
}
