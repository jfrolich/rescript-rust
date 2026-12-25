type fst2<'a, 'b> = 'a
let w: fst2<unit, 'b>
let call: int => fst2<unit, 'b>
let equal: (fst2<string, int>, fst2<string, int>) => bool
