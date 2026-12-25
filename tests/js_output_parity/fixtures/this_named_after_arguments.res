type s = {a: int, b: int}
@val external ext: 'a => int = "ext"
let f = @this (param: s, {a: c, b: d}: s) => ext((param, c, d))
let g = () => { let h = @this (param: s, {a: c, b: d}: s, {a: e}: s) => ext((param, c, d, e)); ext(h) }
let k = @this (self: s, x: int) => ext((self, x))
let l = @this (param: s, x: int) => { let param = ext((x, param)); let q = ({b}: s) => ext((b, x, param)); ext((q, param)) }
let m = @this (param: s, {a}: s) => { let q = ({b}: s) => ext((b, param, a)); ext(q) }
