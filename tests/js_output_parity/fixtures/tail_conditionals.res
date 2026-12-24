// Conditionals in return position, with calls of the function itself.
@val external log: 'a => unit = "console.log"
@val external test: int => bool = "test"
@val external number: int => int = "number"

// The test keeps its sense: the other branch is not a single `return`.
let rec underAnd = n =>
  if test(1) && test(2) {
    underAnd(n - 1)
  } else {
    log(1)
    number(n)
  }

let rec underAndGuarded = n =>
  if test(1) && test(2) {
    underAndGuarded(n - 1)
  } else if test(3) {
    throw(Not_found)
  } else {
    log(1)
    number(n)
  }

let rec underAndSingle = n =>
  if test(1) && test(2) {
    underAndSingle(n - 1)
  } else {
    number(n)
  }

// The values of the branches that OCaml throws away use up loop labels.
let rec labels = n =>
  if n > 3 {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    labels(n - 1)
  } else if test(2) {
    log(9)
    1
  } else {
    log(1)
    2
  }

let labelsWithoutLoop = n =>
  if n > 3 {
    ignore(test(1) ? 1 : 2)
  } else if test(2) {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
  } else if test(3) {
    ignore(test(4) ? 1 : 2)
  } else {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => break
      | 2 => log(2)
      | 3 => log(3)
      | _ => log(4)
      }
    }
    log(1)
  }

let chain = () =>
  if test(1) {
    ignore(test(2) ? 1 : 2)
  } else if test(3) {
    ignore(test(4) ? 1 : 2)
  } else if test(5) {
    ignore(test(6) ? 1 : 2)
  } else {
    log(0)
  }

// A `switch` of which nothing is left is a statement, not a value.
type shape = Circle(int) | Square(int) | Point
let emptyAfterEffect = (kind, name) => {
  if test(1) {
    ignore(number(1))
    switch name {
    | "a" => ()
    | _ => ignore(kind)
    }
  } else {
    log(2)
  }
  if test(2) {
    ignore(number(2))
    switch kind {
    | Circle(_) => ()
    | Square(n) => ignore(n)
    | Point => ()
    }
  } else {
    log(3)
  }
  log(4)
}

let emptyBeforeEffect = name => {
  if test(1) {
    switch name {
    | "a" => ()
    | _ => ignore(name)
    }
    ignore(number(1))
  } else {
    ignore(number(2))
  }
  log(3)
}

let emptyValue = name => {
  let y = {
    ignore(number(1))
    switch name {
    | "a" => ()
    | _ => ignore(name)
    }
  }
  (y, 1)
}

// Both cases end, so what follows the branch needs no `else`.
exception Ended(string)
let throwingCases = (n, name) => {
  if n > 1 {
    switch name(n) {
    | "u" => throw(Ended("u"))
    | _ => throw(Ended("other"))
    }
  } else {
    log(2)
  }
  log(3)
}

// A short circuit in a returned branch is a conditional too, so OCaml
// compiles its right side once more.
let labelsUnderShortCircuit = n =>
  if n > 5 {
    log(1)
    test(n)
  } else {
    switch number(n) {
    | 6 => throw(Ended("six"))
    | _ =>
      (test(4) || test(5)) && {
          for i in 0 to 2 {
            switch number(i) {
            | 1 => continue
            | 2 => break
            | 3 => log(3)
            | _ => log(4)
            }
          }
          test(6)
        }
    }
  }

// The two equal cases share one body, a static catch: its cases assign when
// OCaml asks for the value first.
let labelsUnderSharedCase = n =>
  if test(1) {
    test(2)
  } else {
    switch n {
    | 0 => test(3)
    | 1 | 3 =>
      if test(4) {
        throw(Ended("four"))
      } else {
        throw(Ended("other"))
      }
    | 6 =>
      test(5) && {
          for i in 0 to 2 {
            switch number(i) {
            | 1 => continue
            | 2 => break
            | 3 => log(3)
            | _ => log(4)
            }
          }
          test(6)
        }
    | _ => test(7)
    }
  }
