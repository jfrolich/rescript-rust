// An expression without an effect ends the file: it is printed with the loops
// before it, which keep their own labels.
@val external log: 'a => unit = "console.log"
@val external number: int => int = "number"

type r = {a: int}
let r = {a: 1}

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

if number(5) == 1 {
while true {
  switch number(3) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
}

ignore(r.a)
