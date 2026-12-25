// The default stands twice: behind the check for an array, which comes before
// the other instances, and at the end. Both are one block, with one `tmp`.
@val external use: 'a => unit = "use"
@val external make: int => int = "make"

@unboxed
type value =
  | List(array<int>)
  | Time(Date.t)
  | Pattern(RegExp.t)
  | Record({size: int})

let statement = (v: value) =>
  switch v {
  | Time(_) => use(1)
  | Pattern(_) => use(2)
  | _ =>
    use(
      try make(1) catch {
      | _ => 2
      },
    )
  }

let result = (v: value) =>
  switch v {
  | Time(_) => 1
  | Pattern(_) => 2
  | _ =>
    make(
      try make(1) catch {
      | _ => 2
      },
    )
  }
