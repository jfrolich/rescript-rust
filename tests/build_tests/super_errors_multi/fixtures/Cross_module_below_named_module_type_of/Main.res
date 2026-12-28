// `C` is typed by a module type of the module type `X` is typed by.
let ok: (Mid.X.C.t, int) = Mid.X.C.pair
let _: (string, string) = (Mid.X.C.v, Mid.X.C.pair)
