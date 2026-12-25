// The statements that end a file number their loop labels one by one, also
// where they are printed as one group.
@val external log: 'a => unit = "console.log"
@val external number: int => int = "number"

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
