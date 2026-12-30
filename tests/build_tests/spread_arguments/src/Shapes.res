type s<'a> = {b: array<'a>, last?: 'a}
type t<'a> = {...s<('a, int)>}
type v<'a> = One({...s<option<'a>>}) | Two({...t<'a>, more: 'a})

let id = (v: t<'a>) => v
let make = x => {b: [(x, 1)], last: (x, 2)}
let first = (v: t<'a>) => Array.getUnsafe(v.b, 0)
