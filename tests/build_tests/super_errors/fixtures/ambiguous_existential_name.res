// An existential made equal to `int` by its constructor is named in the error
// about the equation it would escape, as a `type a` is.
type rec t<_> = Int: t<int> | Str: t<string>
type rec packed = Packed(t<'b>, 'b): packed

let f = (p: packed, u, z: int) =>
  switch p {
  | Packed(Int, n) =>
    switch u {
    | 1 => z
    | _ => n
    }
  | _ => 0
  }
