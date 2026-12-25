// The new lowering of a dispatch: opened when it is one block, and with a copy
// of a default that stands on two sides.
exception E(int)
@val external log: 'a => unit = "log"
@val external number: int => int = "number"
@unboxed type small = @as(3n) A | @as(null) B | Text(string)
type poly = [#c0 | #c1 | #P0(int) | #P1(int)]

// The last `throw` of the inner dispatch ends the branch, which has no `else`.
let afterALet = (x: poly, y: unit => small) => {
  switch x {
  | #P1(_) =>
    switch y() {
    | B => throw(E(2))
    | _ => throw(E(1))
    }
  | _ => log(1)
  }
  log(2)
}

let inALoop = (x: poly, y: unit => small) =>
  for i in 0 to 2 {
    switch x {
    | #P1(_) =>
      switch y() {
      | B => continue
      | _ => throw(E(1))
      }
    | _ => log(i)
    }
  }

// The default of a variant that has cases without and with a payload is
// compiled for each of the two, with what it binds.
type shape = Nothing | Unknown | Circle(int) | Square(int) | Label(int)

let defaultWithALet = (shapes: array<shape>) =>
  switch shapes {
  | [Label(_)] => ()
  | [_, s] | [s] => {
      let q = 2
      if q == 1 {
        ()
      } else {
        log(s)
      }
    }
  | _ => ()
  }

let defaultWithAFunction = (shapes: array<shape>) =>
  switch shapes {
  | [Label(_)] => ()
  | [_, s] | [s] => {
      let q = 2
      if q == 1 {
        ()
      } else {
        log(n => {
          for i in 0 to n {
            log((s, i))
          }
          try log(number(n)) catch {
          | E(m) => log(m)
          }
        })
      }
    }
  | _ => ()
  }
