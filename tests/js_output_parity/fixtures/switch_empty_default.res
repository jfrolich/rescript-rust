// The case of an untagged variant that does nothing becomes an empty
// `default:`. The closing brace of the switch stays on a line of its own.
@unboxed type t = Str(string) | Num(float) | Bool(bool) | Obj({"a": int})
@val external a: int => unit = "a"
@val external c: unit => bool = "c"

let statement = (w: t) => {
  switch w {
  | Str(_) => a(1)
  | Num(_) => a(2)
  | Bool(_) => a(3)
  | Obj(_) => ()
  }
  1
}

let returned = (w: t) =>
  switch w {
  | Str(_) => a(1)
  | Num(_) => a(2)
  | Bool(_) => a(3)
  | Obj(_) => ()
  }

let inLoop = (w: t) => {
  while c() {
    switch w {
    | Str(_) => a(1)
    | Num(_) => a(2)
    | Bool(_) => a(3)
    | Obj(_) => ()
    }
  }
  1
}

let pureDefault = (w: t, n) => {
  switch w {
  | Str(_) => a(1)
  | Num(_) => a(2)
  | Bool(_) => a(3)
  | Obj(_) => ignore(n)
  }
  1
}

let filledDefault = (w: t) => {
  switch w {
  | Str(_) => a(1)
  | Num(_) => a(2)
  | Bool(_) => ()
  | Obj(_) => a(4)
  }
  1
}
