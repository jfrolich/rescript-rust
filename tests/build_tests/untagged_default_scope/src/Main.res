// The default action of an unboxed variant is printed in two clauses of one
// `switch`. OCaml declares its `match` twice in that scope, so the module did
// not load.
@unboxed type value = N(int) | T(string) | B(bool) | D(Date.t) | A(array<int>)

exception IsDate

let classify = (x, y: unit => value) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ =>
    switch y() {
    | T(_) => 3
    | N(_) => 4
    | _ => 5
    }
  }
  r + 1
}

// A variable that is assigned and one that a function captures.
let count = (x, n) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let total = ref(n)
      let add = by => total := total.contents + by
      add(1)
      add(2)
      total.contents
    }
  }
  r + 1
}

// A function that calls itself.
let sum = (x, n) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let rec down = n => n <= 0 ? 0 : n + down(n - 1)
      down(n) + down(1)
    }
  }
  r + 1
}

let seen = ref(0)

// A function called once, in tail position. Put in the place of its call in
// both clauses, its parameter would be declared twice.
let once = (x, y: unit => int): int =>
  switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let add = z => {
        for i in 0 to z {
          seen := seen.contents + i
        }
        z
      }
      add(y())
    }
  }

// The same with a function that calls itself.
let countdown = (x): int =>
  switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ => {
      let rec down = z => z < 1 ? 0 : down(z - 1)
      down(3)
    }
  }

// The default holds the action a third time, for a date.
let deeper = (x, y: unit => int): int =>
  switch x {
  | T(_) => 1
  | A(_) => 4
  | _ => {
      let total = ref(y())
      total := total.contents + 2
      let add = () => total := total.contents + 1
      add()
      add()
      total.contents
    }
  }

// The same with a variable that only a function reads.
let captured = (x, n): int =>
  switch x {
  | T(_) => 1
  | A(_) => 4
  | _ => {
      let own = ref(n)
      let add = () => {
        own := own.contents + 1
        seen := seen.contents + own.contents
      }
      add()
      add()
      n
    }
  }
