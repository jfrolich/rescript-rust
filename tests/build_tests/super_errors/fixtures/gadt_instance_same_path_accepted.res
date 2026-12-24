// gadt_instance_same_path_ambiguous.res with the type of `w` given: nothing
// outside the case is lowered to.
type rec t<_> = Int: t<int> | Str: t<string>
let f = (type a, x: t<a>, z: int, w: a) =>
  switch x {
  | Int => {
      let v0: int = true ? z : w
      let _ = [v0, w]
      ()
    }
  | Str => ()
  }
