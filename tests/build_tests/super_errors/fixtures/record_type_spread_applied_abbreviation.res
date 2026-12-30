type t<'a> = {x: 'a}
type al = t<int>
type q = {...al, y: int}
let v: q = {x: 1, y: 1}
