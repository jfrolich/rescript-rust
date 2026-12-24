// A `break` has a label only inside a printed `switch`. A string `switch` with
// one case is an `if`; several exits of a match are the cases of a `switch`.
@val external log: 'a => unit = "console.log"
@val external number: int => int = "number"
@val external text: int => string = "text"
@val external decimal: int => float = "decimal"

type letter = A | B | C | D | E | F | G | H
@val external letter: int => letter = "letter"

let oneCase = () =>
  for i in 0 to 3 {
    switch text(i) {
    | "a" => {
        log(1)
        break
      }
    | _ => log(3)
    }
  }

let oneCaseValue = () =>
  for i in 0 to 3 {
    let value = switch text(i) {
    | "a" => {
        if number(i) == 1 {
          break
        }
        2
      }
    | _ => 3
    }
    log(value)
  }

let twoCases = () =>
  for i in 0 to 3 {
    switch text(i) {
    | "a" => {
        log(1)
        break
      }
    | "b" => log(5)
    | _ => log(3)
    }
  }

let loopInScrutinee = () =>
  for i in 0 to 3 {
    switch {
      if number(i) == 1 {
        break
      }
      text(i)
    } {
    | "a" => log(1)
    | "b" => log(5)
    | _ => log(3)
    }
  }

let severalExits = () =>
  for i in 0 to 3 {
    switch decimal(i) {
    | 1. => ()
    | 1.5 => log(9)
    | 2.5 | 0. => {
        log("a")
        log(number(i))
        log(number(i) + 1)
      }
    | _ => {
        if number(i) == 1 {
          continue
        }
        log("c")
        log(number(i))
        log(number(i) + 2)
      }
    }
    log("end")
  }

let found = i =>
  for j in 0 to 3 {
    switch number(j) {
    | 1 => break
    | 2 => log(i)
    | 3 => log(5)
    | 7 => log(6)
    | _ => log(3)
    }
  }

// The default is compiled first, so its loop has the first label.
let defaultFirst = () => {
  let value = switch letter(1) {
  | A => {
      for i in 0 to 3 {
        switch number(i) {
        | 1 => break
        | 2 => log(2)
        | 3 => log(5)
        | 7 => log(6)
        | _ => log(3)
        }
      }
      1
    }
  | B => 7
  | C => 8
  | D => 9
  | _ => {
      for i in 0 to 3 {
        switch number(i) {
        | 1 => break
        | 2 => log(2)
        | 3 => log(5)
        | 7 => log(6)
        | _ => log(4)
        }
      }
      10
    }
  }
  value + value
}

// One handler that is taken from two places is an `if`, no `switch`: its
// `break` and `continue` need no label.
let oneHandler = (x, y, test, log) =>
  for i in 0 to 3 {
    switch (x, y) {
    | (1, 2) | (2, 1) =>
      if test(i) {
        break
      } else {
        log("a")
      }
    | (3, _) if test(1) => log("b")
    | _ => log("c")
    }
  }

let oneHandlerWithParameter = (x: option<int>, y, test, log) =>
  while test(0) {
    switch (x, y) {
    | (Some(k), 1) | (None, k) =>
      if test(k) {
        continue
      } else {
        log("k")
      }
    | _ => log("c")
    }
    log("end")
  }
