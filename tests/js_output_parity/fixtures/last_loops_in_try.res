// Loops with a label in a `try`, in closures that are assigned and in a branch
// that is a sequence.
@val external log: 'a => unit = "console.log"
@val external number: int => int = "number"

type r = {mutable f: unit => unit}
let r = {f: () => ()}

try {
while true {
  switch number(1) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
while true {
  switch number(2) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
} catch {
| _ =>
while true {
  switch number(3) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
}

r.f = () => {
while true {
  switch number(4) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
while true {
  switch number(5) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
}

r.f = () => {
while true {
  switch number(6) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
}

if number(7) == 7 {
  log(1)
while true {
  switch number(8) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
while true {
  switch number(9) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
}

while true {
  switch number(10) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
