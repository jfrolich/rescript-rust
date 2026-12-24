// The name of a polymorphic variant is a number at run time when it is one
// digit, or digits that do not start with zero; any other name is a string.
let numbers = (#0, #8, #10, #"7")
let strings = (#08, #00, #0001, #"-5", #"+5", #"5a", #"1_0")
let blocks = (#8(1), #08(1), #"-5"(1))

let name = x =>
  switch x {
  | #8 => "8"
  | #0 => "0"
  | #10 => "10"
  | _ => "other"
  }

let paddedName = x =>
  switch x {
  | #08 => "08"
  | #0001 => "0001"
  | #"-5" => "-5"
  | _ => "other"
  }

let payload = x =>
  switch x {
  | #08(n) => n
  | #8(n) => n + 1
  | #"+5"(n) => n + 2
  }

let same = x => x == #08
let printed = (x: [#8 | #9]) => (x :> int)
