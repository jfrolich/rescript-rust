// `%equal` becomes this comparison at type string; it is no name of its own.
external eq: (string, string) => bool = "%eqstring"
let x = eq("a", "b")
