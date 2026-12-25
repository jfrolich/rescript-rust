type p = {f: 'a. 'a => int}
let same = x => x
let make = o => {
  let _ = o("a") + 1
  {f: same(o)}
}
