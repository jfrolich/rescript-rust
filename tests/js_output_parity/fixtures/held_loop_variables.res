// Range loops whose first value is held before them, since it is a call and the
// bound needs a statement: the variable is declared before the loop, which
// declares none. Here such a loop is made more than once.
@val external start: unit => int = "start"
@val external limit: unit => option<int> = "limit"
@val external log: int => unit = "log"

// In a function that is inlined twice.
let count = @inline by => {
  for i in start() to switch limit() {
  | Some(n) => n * by
  | None => by
  } {
    log(i + by)
  }
}

let twice = () => {
  count(1)
  log(0)
  count(2)
}

let branches = b => b ? count(3) : count(4)

// In the clause of a dispatch that is printed twice, for a string and at the
// end: the statement is copied, and both copies print the same names.
@unboxed
type value =
  | @as(1.5) Half
  | @as(1) One
  | List(array<int>)
  | Pattern(RegExp.t)
  | Date(Date.t)
  | Text(string)

let copied = value =>
  switch value {
  | Pattern(_) => log(1)
  | Half => log(2)
  | One => log(3)
  | _ =>
    for i in start() to switch limit() {
    | Some(n) => n
    | None => 5
    } {
      log(i)
    }
  }

// With a loop in it that is held too, and a function that keeps both variables.
@val external later: (unit => unit) => unit = "later"
let captured = value =>
  switch value {
  | Pattern(_) => log(1)
  | Half => log(2)
  | One => log(3)
  | _ =>
    for i in start() downto switch limit() {
    | Some(n) => n
    | None => 5
    } {
      for j in start() to switch limit() {
      | Some(n) => n + i
      | None => i
      } {
        later(() => log(i + j))
      }
    }
  }
