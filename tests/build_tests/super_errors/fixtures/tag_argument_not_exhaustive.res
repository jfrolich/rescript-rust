// A match closes the row of its value, but not the type a tag's argument has:
// `#K(Str)` is a missing case of a tag whose cases name `Int` only.
type rec t<_> = Int: t<int> | Str: t<string>

let bare = kk =>
  switch kk {
  | #K(Int) => 1
  | #N => 2
  }

let pair = (x, kk) =>
  switch (x, kk) {
  | (1, #K(Int)) => 1
  | (_, #K(Int)) => 3
  | (_, #N) => 2
  }

let payload = kk =>
  switch kk {
  | #K(Int, #A) => 1
  | #K(Int, #B) => 2
  }

let parameter = (#K(Int)) => 1

// The type says what the argument is
let annotated = (kk: [#K(t<int>) | #N]) =>
  switch kk {
  | #K(Int) => 1
  | #N => 2
  }
