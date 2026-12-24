// The integers and bigints of `@as`: a radix prefix, separators and zeros in front
// (compiler/core/js_exp_make.ml, literal_tag; compiler/ml/ast_payload.ml,
// is_single_int).

// Integers and bigints.
type integers =
  | @as(0x10) Hex(int)
  | @as(0b11) Binary(int)
  | @as(1_000) Separated(int)
  | @as(-007) Leading(int)

let integers = x => (Hex(x), Binary(x), Separated(x), Leading(x))
let ofIntegers = value =>
  switch value {
  | Hex(x) => x
  | Binary(_) => 1
  | Separated(_) => 2
  | Leading(_) => 3
  }

type bigints =
  | @as(1_000n) Separated(int)
  | @as(007n) Leading(int)
  | @as(-12n) Negative(int)
  | @as(0n) Zero(int)

let bigints = x => (Separated(x), Leading(x), Negative(x), Zero(x))
let ofBigints = value =>
  switch value {
  | Separated(x) => x
  | Leading(_) => 1
  | Negative(_) => 2
  | Zero(_) => 3
  }

type bigintConstants =
  | @as(1_000n) Separated
  | @as(007n) Leading
  | @as(-12n) Negative

let bigintConstants: array<bigintConstants> = [Separated, Leading, Negative]
let ofBigintConstants = (value: bigintConstants) =>
  switch value {
  | Separated => 0
  | Leading => 1
  | Negative => 2
  }

// The integer of an external's argument, of a label of an object and of a
// polymorphic variant, where the next one counts on from it.
@val external constant: (@as(0x10) _, @as(-1_000) _, @as(json`0x10`) _, int) => int = "constant"
@obj external labels: (~a: @as(0b11) _, ~b: int) => {..} = ""
@val
external choice: (@int [#a | @as(0x10) #b | #c | @as(1_000) #d | #e], int) => int = "choice"
let external_ = x => (constant(x), labels(~b=x), choice(#b, x), choice(#c, x), choice(#e, x))
let choose = (key, x) => choice(key, x)

// More than 32 bits: printed as an int32.
@val
external wide: (
  @as(0xffffffff) _,
  @as(2147483648) _,
  @as(4294967296) _,
  @as(0x7fffffffffffffff) _,
  int,
) => int = "wide"
@obj
external wideLabels: (
  ~a: @as(0xffffffff) _,
  ~b: @as(2147483648) _,
  ~c: @as(4294967296) _,
  ~d: int,
) => {..} = ""
@val
external wideChoice: (
  @int [#a | @as(0xffffffff) #b | #c | @as(2147483648) #d | #e | @as(4294967296) #f | #g],
  int,
) => int = "wideChoice"
let wide_ = x => (wide(x), wideLabels(~d=x))
let wideChoices = x => (
  wideChoice(#b, x),
  wideChoice(#c, x),
  wideChoice(#d, x),
  wideChoice(#e, x),
  wideChoice(#f, x),
  wideChoice(#g, x),
)
let chooseWide = (key, x) => wideChoice(key, x)
