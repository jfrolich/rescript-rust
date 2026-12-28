// A private row read through an alias is the type of the module itself.
module Q = Lib.M
let x: Q.h = Lib.M.g()
let y: Lib.M.h = Q.g()
let _: string = (x, y)
