// The neighbours of absent_tag.res: each tag is one its type can have.
let closed = (x: [< #A | #B]) => {
  let _ = switch x {
  | #A => 0
  | _ => 9
  }
  let _ = switch x {
  | #A => 0
  | #B => 1
  }
  x
}
let open_ = (x: [> #A]) => {
  let _ = switch x {
  | #A => 0
  | _ => 9
  }
  let _ = switch x {
  | #C => 0
  | _ => 1
  }
  x
}
type fixed = {f: 'a. ([< #A | #B] as 'a) => int}
let fixed = {
  f: x =>
    switch x {
    | #A => 0
    | #B => 1
    },
}
let presentLater = x => {
  let first = switch x {
  | #A => 0
  | #C => 1
  }
  let _ = x == #C
  first
}
