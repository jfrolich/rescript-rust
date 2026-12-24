// A read of an element of an array literal is the element as soon as it is
// built, so what is around it is simplified with it (js_exp_make.ml:530).
@val external f: int => int = "f"
@val external use: 'a => unit = "use"
@get_index external at: (array<'a>, int) => 'a = ""
external unsafeGet: (array<'a>, int) => 'a = "%array_unsafe_get"
let a = () => unsafeGet([1, 2], 0) + 1
let b = n => unsafeGet([true, n], 0) ? f(1) : f(2)
let c = n => if at([n, false], 1) { use(1) } else { use(2) }
let d = n => unsafeGet([x => x + n, f], 0)(3)
let e = n => unsafeGet([f, x => x + n], 0)(3)
let g = n => !unsafeGet([n, true], 1)
let h = n => unsafeGet([n, 1], 1) == 1
let i = n => switch unsafeGet([n, 1], 1) { | 1 => "a" | 2 => "b" | _ => "c" }
let j = n => { ignore(unsafeGet([n, 1], 0)); f(2) }
let k = n => { ignore(unsafeGet([n, 1], 7)); f(2) }
let l = n => { ignore((unsafeGet([n, n + 1], 1), f(3))); f(2) }
let m = n => { let z = (unsafeGet([n, n + 1], 0), f(3)); use(z); let (p, q) = z; () => p + q }
let m2 = n => { let z = (unsafeGet([n, 4], 1), at([f, f], 0), unsafeGet([true, false], 0), f(n)); let (p, q, r, s) = z; () => q(p + s) > 3 && r }
let o = n => unsafeGet(["a", n], 0) ++ "b"
let p = n => { let x = unsafeGet([n, 1], 0); x + x }
let q = n => { let x = unsafeGet([[n, 1], [3, 4]], 1); unsafeGet(x, 0) + unsafeGet(x, 1) }
let r = n => Array.length(unsafeGet([[n, 1], [3, 4]], 1))
let s = n => `x${unsafeGet(["a", n], 0)}`
let t = n => unsafeGet([Some(n), None], 0) == None
let u = n => switch unsafeGet([Some(n), None], 0) { | Some(x) => f(x) | None => 0 }
let v = n => unsafeGet([None, Some(n)], 0) == None
let w = n => typeof(unsafeGet([1, n], 0)) == #number
let x = n => { while unsafeGet([false, n], 0) { use(1) } }
let y = n => { for z in unsafeGet([1, n], 0) to unsafeGet([n, 2], 1) { use(z) } }
let z = n => -unsafeGet([1, n], 0)
let aa = n => unsafeGet([1.5, n], 0) *. 2.
let ab = n => unsafeGet([(n, 1), (2, n)], 0) == (n, 1)
let ac = n => { let (a, b) = unsafeGet([(f(n), 1)], 0); a + b }
let ad = () => { let (a, b) = unsafeGet([(1, 2)], 0); a + b }
type rr = {p: int, q: bool}
let ae = n => ({p: n, q: true}: rr).q ? 1 : 2
let af = n => unsafeGet([{p: n, q: true}], 0).q ? 1 : 2
let ag = n => { use(1); unsafeGet([n, 1], 1) }->ignore
let ah = async n => await unsafeGet([n, n], 0)

let beyond = n => unsafeGet([n, 1], 5)
let effect = n => unsafeGet([f(n), 2], 1)
let nested = n => unsafeGet([[n, 1], [2, n]], 0)->unsafeGet(1)

// A field an external reads by its name alone is not looked up in a literal.
@get external p1: 'a => int = "p"
type literal = {p: int, q: int}
let named = n => p1({p: n, q: 1})
let namedObject = n => p1({"p": n})
let namedVariable = n => {
  let r = {p: n, q: 1}
  p1(r)
}

// A read replaced by `undefined` stays the value of its declaration.
let held = (n: int, m: int) => {
  let t = (m, unsafeGet([None, Some(n)], 0))
  let (_, b) = t
  () => (b, m)
}
