@val external see: string => unit = "see"
%%private(let unused = () => Early.used)
let load = () => import(Early.other)
see("NamedTwice")
