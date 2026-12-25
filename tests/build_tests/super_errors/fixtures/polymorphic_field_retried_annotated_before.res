type p = {f: 'a. 'a => int}
let same = x => x
let make = o => {
  let _ = (o: string => int)
  {f: same(o)}
}
