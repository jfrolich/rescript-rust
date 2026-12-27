let both = (x: Library.level) => {
  let all = [#low, #high]
  let _ = [all, [x]]
  all
}
let _: unit = both
