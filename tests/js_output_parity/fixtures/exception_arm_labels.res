// The handler of a `switch` with an exception arm has a label of its own, also
// where the function around it is copied into its own body.
@val external three: unit => 'b = "three"
@val external test: ('a, 'b) => bool = "test"
exception Stop(int)
exception StopAt(string, int)
type value = Empty | Pair(string, int) | Nested((int, string))

let rec copied = (n, x) =>
  switch x {
  | Pair("t" | _, 0) =>
    switch true {
    | true if test(n, 7) =>
      switch test(1, n) {
      | true => n
      | false => 1
      | exception (Stop(p) | StopAt(_, p)) => p
      }
    | _ => n
    }
  | Nested((_, _)) => 2
  | Empty =>
    switch (three(): (int, string, bool)) {
    | (1, "a", _) | (_, "b", true) if test(1, 1) => 1
    | (2, _, _) => 5
    | (_, "a", true) => 6
    | _ => 2
    }
  | Pair(_, 1) => 0
  | _ => copied(1, x)
  }
