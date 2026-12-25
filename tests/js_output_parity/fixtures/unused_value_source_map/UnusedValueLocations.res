// The first statement of a clause has a location. When it is a declaration
// that nothing uses, its value keeps that location in the callback of an
// inlined function, and loses it in a clause that the pass reaches.
@val external one: int => int = "one"
@val external pair: (int, int) => int = "pair"
@val external later: (unit => int) => int = "later"

let argument = (n, s) => {
  let run = k => {
    let x = later(k)
    let y = later(k)
    pair(x, y)
  }
  switch n {
  | 0 =>
    run(() =>
      switch s {
      | "a" =>
        let u = one(1)
        ignore(u)
        one(2)
      | "b" =>
        let u = one(3)
        ignore(u)
        one(4)
      | "c" => one(5)
      | _ => 0
      }
    )
  | _ => 0
  }
}

let reached = s =>
  switch s {
  | "a" =>
    let u = one(1)
    ignore(u)
    one(2)
  | "b" =>
    let u = one(3)
    ignore(u)
    one(4)
  | "c" => one(5)
  | _ => 0
  }
