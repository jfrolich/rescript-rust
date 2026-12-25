// Two errors: the first one compiled is reported.
external has: dict<int> => bool = "%dict_has"
@val external use: (bool, promise<int>) => int = "use"

let f = d => use(has(d), import(Lowering_errors_dep.Inner.other))
