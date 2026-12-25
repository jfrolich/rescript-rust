// A value named `param` that two patterns take apart: the first variable of `c`
// is not used in the end, and the value is still bound field by field. OCaml
// does not compile a program that uses it (`field_read_twice` in build_tests).
@val external ext: 'a => int = "ext"
type t = {a: int, b?: int, c: int}
let alias = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; let dead = r; ext(p) }
let closure = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; let dead = () => r; ext(p) }
let constant = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; if false { ext(r) } else { ext(p) } }
let inTuple = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; let t = (r, 1); let (_, z) = t; ext((p, z)) }
let object = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: r} = param; let v = {"x": r}; ext(p) }
let unused = () => { let param: t = {a: ext(1), b: 2, c: 3}; let {a: p} = param; let {c: _} = param; ext(p) }
