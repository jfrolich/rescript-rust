// The integer constants at the edges of what the compiler reads: 63 bits, of
// which it prints the low 32.
@@warning("-107")

let largest = 4611686018427387903
let largestAndOne = 4_611_686_018_427_387_904
let smallest = -4611686018427387904
let zeros = 0004611686018427387904
let hexLargest = 0x3fffffffffffffff
let hexWraps = 0x4000000000000001
let hexAll = 0X7FFF_FFFF_FFFF_FFFF
let hexAllNegative = -0x7fffffffffffffff
let octalAll = 0o777777777777777777777
let binary = 0b1111_0000_
let int32Largest = 2147483647
let int32Wraps = 2147483648
let uint32Largest = 4294967295

let name = x =>
  switch x {
  | 0x4000000000000001 => "one"
  | -4611686018427387904 => "zero"
  | 4294967295 => "minus one"
  | 0o777 => "octal"
  | _ => "other"
  }
