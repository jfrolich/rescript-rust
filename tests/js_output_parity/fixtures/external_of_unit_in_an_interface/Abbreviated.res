type fst2<'a, 'b> = 'a
@val external w: fst2<unit, 'b> = "w"
@val external call: int => fst2<unit, 'b> = "call"
external equal: ('a, 'a) => bool = "%equal"
