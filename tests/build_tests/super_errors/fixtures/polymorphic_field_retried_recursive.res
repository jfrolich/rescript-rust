external length: string => int = "length"
type p = {f: 'a. 'a => int}
let same = x => x
let rec make = _ => {f: same(other)}
and other = (x: string) => length(x)
