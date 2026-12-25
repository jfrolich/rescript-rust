// Only a top-level declaration numbers its loop labels from 0.
@val external log: 'a => unit = "console.log"
@val external test: int => bool = "test"
@val external number: int => int = "number"

let inFunction = n => {
  let a = {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    let b = number(n)
    log(b)
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    b + 1
  }
  log(a)
  for j in 0 to 2 {
    switch number(j) {
    | 1 => continue
    | 2 => break
    | 3 => log(3)
    | _ => log(4)
    }
  }
  number({
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    log(5)
    number(a)
  })
}

let inBranch = n =>
  if test(n) {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    log(1)
  } else {
    for j in 0 to 2 {
      switch number(j) {
      | 1 => continue
      | 2 => break
      | 3 => log(3)
      | _ => log(4)
      }
    }
    log(2)
  }

let rec recursive = n => n > 0 ? recursive(n - 1) : other(n)
and other = n => n > 5 ? recursive(n - 2) : 0

for j in 0 to 2 {
  switch number(j) {
  | 1 => continue
  | 2 => break
  | 3 => log(3)
  | _ => log(4)
  }
}

let afterGroups = {
  for j in 0 to 2 {
    switch number(j) {
    | 1 => continue
    | 2 => break
    | 3 => log(3)
    | _ => log(4)
    }
  }
  log(6)
  for j in 0 to 2 {
    switch number(j) {
    | 1 => continue
    | 2 => break
    | 3 => log(3)
    | _ => log(4)
    }
  }
  number(7)
}
