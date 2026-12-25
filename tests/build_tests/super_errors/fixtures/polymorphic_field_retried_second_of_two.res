type p = {f: 'a. 'a => int, g: 'a. 'a => int}
let same = x => x

let make = o => {
  let _ = (o: string => int)
  {f: _ => 1, g: same(o)}
}
