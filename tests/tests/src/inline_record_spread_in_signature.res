type point = {x: int, label?: string}
type color = {@as("c") color: string, mutable count: int}
type wrap<'a> = {value: 'a}
type names = {"name": string}

type shape =
  | Circle({...point, radius: int})
  | Square({side: int, ...point, ...color})
  | @as("plain") Plain({...point})
  | Named({...names})

type boxed<'a> = Boxed({...wrap<array<'a>>, count: int}) constraint 'a = option<'b>

type hidden = Hidden({...point, secret: int})
let hide = x => Hidden({x, secret: 1})
