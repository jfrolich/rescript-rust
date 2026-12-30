type p<'a, 'b> = {x: 'a, y: int}
type q<'a> = p<int, 'a>

type t = {...q<string>}
