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
