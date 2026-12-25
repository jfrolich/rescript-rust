// An element nothing reads leaves a declaration that is not printed. The module
// it names is imported all the same when the declaration is in a statement
// that stays: OCaml's list of required modules reads every declaration.
@val external eff: int => int = "eff"
@val external log: 'a => unit = "log"

let inFunction = n => {
  let p = (Float.fromString, eff(n))
  let (_, y) = p
  log(y)
  y
}

let inBranch = n =>
  if n > 1 {
    let p = (Int.fromString, eff(1))
    let (_, y) = p
    log(y)
    log(y)
  }

for i in 0 to 2 {
  let p = (Array.make, eff(i))
  let (_, y) = p
  log(y)
  log(y)
}

// At the top the declaration goes, and its import with it.
%%private(let q = (String.make, eff(3)))
%%private(let (_, z) = q)
log(z)
