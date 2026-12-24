// `[v0, w]` lowers `int`, a member of the set of `a`, below its equation:
// both elements are the constructor `int`.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, z: int, w) =>
  switch x {
  | Int => {
      let v0 = true ? z : (w: a)
      let _ = [v0, w]
      ()
    }
  | Str => ()
  }
