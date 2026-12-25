type p = {mutable f: 'a. 'a => int}
let same = x => x
let set = (r, o) => {
  let _ = (o: string => int)
  r.f = same(o)
}
