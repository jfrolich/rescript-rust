// Three loops with a label, the second with two, after a call that ends no
// group of its own.
@val external log: 'a => unit = "console.log"
@val external number: int => int = "number"

log(0)

while true {
  switch number(1) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}

for i in 0 to 2 {
  while true {
    switch number(i) {
    | 1 => break
    | 2 => log(2)
    | 3 => log(3)
    | _ => log(4)
    }
  }
  switch number(2) {
  | 1 => continue
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}

while true {
  switch number(3) {
  | 1 => break
  | 2 => log(2)
  | 3 => log(3)
  | _ => log(4)
  }
}
