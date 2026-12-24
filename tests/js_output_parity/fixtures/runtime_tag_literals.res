// The literal of a runtime tag is written as the constant it is, wherever it
// stands: a hexadecimal float, one with separators
// (compiler/core/js_exp_make.ml, literal_tag).

// A block with a payload: TAG, its case in a switch, its test in an if.
type payload =
  | @as(0x1.8) Hex(int)
  | @as(0x1p3) HexPower(int)
  | @as(-0x1p-1) HexNegative(int)
  | @as(0x1p70) HexLarge(int)
  | @as(1_000.5) Separated(int)
  | @as(2.50) Zeros(int)
  | @as(1e3) Exponent(int)
  | @as(5.) Dot(int)
  | @as(-1.5) Negative(int)
  | @as(007.5) Leading(int)

let payloads = x => (
  Hex(x),
  HexPower(x),
  HexNegative(x),
  HexLarge(x),
  Separated(x),
  Zeros(x),
  Exponent(x),
  Dot(x),
  Negative(x),
  Leading(x),
)

let ofPayload = value =>
  switch value {
  | Hex(x) => x
  | HexPower(_) => 1
  | HexNegative(_) => 2
  | HexLarge(_) => 3
  | Separated(_) => 4
  | Zeros(_) => 5
  | Exponent(_) => 6
  | Dot(_) => 7
  | Negative(_) => 8
  | Leading(_) => 9
  }

let isHex = value =>
  switch value {
  | Hex(_) => true
  | _ => false
  }

let isSeparated = value =>
  switch value {
  | Separated(_) => true
  | _ => false
  }

let isLeading = value =>
  switch value {
  | Leading(_) => true
  | _ => false
  }

// Constant blocks, also inside another constant.
let constants = [Hex(1), HexNegative(2), Separated(3), Dot(4), Leading(5)]
let nested = Some((Hex(1), list{Separated(2)}))

// An inline record, and a tag of another name.
@tag("kind")
type inline =
  | @as(0x1.8) Record({a: int})
  | @as(1_000.5) Other({b: int})
  | @as(0x1p3) Third({c: int})

let inline = a => (Record({a: a}), Other({b: a}), Third({c: a}))
let ofInline = value =>
  switch value {
  | Record({a}) => a
  | Other({b}) => b
  | Third({c}) => c
  }

// Constructors without a payload.
type constant =
  | @as(0x1.8) Hex
  | @as(0x1p3) HexPower
  | @as(-0x1p-1) HexNegative
  | @as(1_000.5) Separated
  | @as(2.50) Zeros
  | @as(1e3) Exponent
  | @as(5.) Dot
  | @as(007.5) Leading

let all: array<constant> = [Hex, HexPower, HexNegative, Separated, Zeros, Exponent, Dot, Leading]
let ofConstant = (value: constant) =>
  switch value {
  | Hex => "hex"
  | HexPower => "power"
  | HexNegative => "negative"
  | Separated => "separated"
  | Zeros => "zeros"
  | Exponent => "exponent"
  | Dot => "dot"
  | Leading => "leading"
  }
let isHexConstant = (value: constant) => value == Hex
let isSeparatedConstant = (value: constant) =>
  switch value {
  | Separated => true
  | _ => false
  }

// Constant and payload constructors of one type.
type mixed =
  | @as(0x1.8) Bare
  | @as(1_000.5) Bare2
  | @as(0x1p-1) Payload(int)
  | @as(2_000.5) Payload2(int)

let mixed = x => (Bare, Bare2, Payload(x), Payload2(x))
let ofMixed = value =>
  switch value {
  | Bare => 0
  | Bare2 => 1
  | Payload(x) => x
  | Payload2(x) => x + 1
  }

// The literals of an untagged variant.
@unboxed
type untagged =
  | @as(0x1.8) Hex
  | @as(1_000.5) Separated
  | @as(-0x1p-1) HexNegative
  | Text(string)

let untagged = x => (Hex, Separated, HexNegative, Text(x))
let ofUntagged = value =>
  switch value {
  | Hex => "hex"
  | Separated => "separated"
  | HexNegative => "negative"
  | Text(text) => text
  }

@unboxed
type untaggedNumber =
  | @as(0x1.8) Hex
  | @as(1_000.5) Separated
  | Number(float)

let ofUntaggedNumber = value =>
  switch value {
  | Hex => 1.
  | Separated => 2.
  | Number(number) => number
  }
