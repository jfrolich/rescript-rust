// A constructor used as a condition. The `if` stays for a float or a bigint
// literal, whose digits decide, and folds for every other literal.
external cast: 'a => 'b = "%identity"
@val external log: 'a => unit = "console.log"

type literal =
  | @as(0.0) ZeroFloat
  | @as(2.5) Float
  | @as(0n) ZeroBigint
  | @as(3n) Bigint
  | @as("") EmptyString
  | @as("s") String
  | @as(true) True
  | @as(false) False
  | @as(null) Null
  | @as(undefined) Undefined

type integer = | @as(0) ZeroInt | @as(1) Int

let twice = value => {
  let count = ref(0)
  while count.contents < 2 {
    count := count.contents + 1
    log(value)
  }
}

if cast(ZeroFloat) { log(1) } else { twice("zero float") }
if cast(Float) { log(2) } else { twice("float") }
if cast(ZeroBigint) { log(3) } else { twice("zero bigint") }
if cast(Bigint) { log(4) } else { twice("bigint") }
if cast(EmptyString) { log(5) } else { twice("empty string") }
if cast(String) { log(6) } else { twice("string") }
if cast(ZeroInt) { log(7) } else { twice("zero int") }
if cast(Int) { log(8) } else { twice("int") }
if cast(True) { log(9) } else { twice("true") }
if cast(False) { log(10) } else { twice("false") }
if cast(Null) { log(11) } else { twice("null") }
if cast(Undefined) { log(12) } else { twice("undefined") }

let zeroBigint = () =>
  if cast(ZeroBigint) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("ZeroBigint")
    }
  }

let float = () =>
  if cast(Float) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("Float")
    }
  }

let bigint = () =>
  if cast(Bigint) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("Bigint")
    }
  }

let emptyString = () =>
  if cast(EmptyString) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("EmptyString")
    }
  }

let string = () =>
  if cast(String) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("String")
    }
  }

let zeroInt = () =>
  if cast(ZeroInt) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("ZeroInt")
    }
  }

let null = () =>
  if cast(Null) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("Null")
    }
  }

let inFunction = () =>
  if cast(ZeroFloat) {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("in function")
    }
  }

let choose = condition =>
  if condition {
    log(1)
  } else {
    let count = ref(0)
    while count.contents < 2 {
      count := count.contents + 1
      log("chosen")
    }
  }
choose(cast(ZeroFloat))
choose(cast(ZeroBigint))
choose(cast(Int))

let small = condition =>
  if condition {
    log(1)
  } else {
    log(2)
    log(3)
    log(4)
    log(5)
  }
small(cast(ZeroFloat))
small(cast(Int))

switch (cast(ZeroFloat): bool) {
| true => log(1)
| false => twice("switch")
}

let value = if cast(ZeroBigint) { inFunction() } else { twice("value") }
let isTrue: bool = if cast(ZeroFloat) { true } else { false }
let isFalse: bool = if cast(Float) { false } else { true }
