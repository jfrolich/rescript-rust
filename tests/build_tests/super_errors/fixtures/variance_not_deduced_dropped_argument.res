// `fst2` drops its second argument, so the result does not determine 'b.
type fst2<'a, 'b> = 'a
type rec t<'p> = G('b): t<fst2<int, 'b>>
