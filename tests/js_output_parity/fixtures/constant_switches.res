// A switch on a constant leaves the statements of the case it takes. Only the
// `break` that ends the case goes, not a `break` of the source.
external cast: 'a => 'b = "%identity"
@val external log: 'a => unit = "console.log"

type letter = A | B | C
type number = | @as(1) One | @as(2) Two | @as(3) Three

let ofLetters = () =>
  for i in 0 to 3 {
    switch (cast("B"): letter) {
    | A | B => {
        log(i)
        break
      }
    | C => log(1)
    }
  }

let ofNumbers = () =>
  for i in 0 to 3 {
    switch (cast(2): number) {
    | One | Two => {
        log(i)
        break
      }
    | Three => log(1)
    }
  }

let numberValue = () =>
  for _ in 0 to 3 {
    let value = switch (cast(1): number) {
    | One => {
        log("one")
        10
      }
    | Two => 20
    | Three => 30
    }
    log(value)
  }

let topLevelNumber = switch (cast(1): number) {
| One => 10
| Two => 20
| Three => 30
}

let twice = value => {
  let count = ref(0)
  while count.contents < 2 {
    count := count.contents + 1
    log(value)
  }
}

// Two integers known only after the constructors became numbers.
if cast(Two) !== 0 { log("different") } else { twice("same") }
if 0 !== cast(Two) { log("different") } else { twice("same") }
if cast(Two) === 2 { log("same") } else { twice("different") }
if cast(Two) < 3 { log("less") } else { twice("not less") }

// The declaration takes the value of a constant `switch`, not of a constant
// `if`.
@val external flag: bool = "flag"
type name = P | Q | R

let ofSwitch = () => {
  log(
    switch (cast(R): string) {
    | "" => 1
    | "b" if flag => throw(Not_found)
    | "a" => 2
    | _ => 7
    },
  )
}
let ofIf = () => {
  log(
    switch (cast(R): string) {
    | "a" => {
        log(1)
        2
      }
    | _ => 7
    },
  )
}
let topLevelIf = switch (cast(R): string) {
| "R" => 2
| _ => {
    log(1)
    7
  }
}
let topLevelBigint = switch (cast(1n): bigint) {
| 1n | 0n => 7
| 10n => 8
| _ => {
    let other = flag ? 1 : 2
    log(other)
    log(other)
    3
  }
}
log((topLevelIf, topLevelBigint))
