// Programs whose JavaScript needs parentheses the OCaml compiler leaves out:
// its text does not parse, or is another program. input.js runs each.
@val external see: 'a => unit = "globalThis.see"
@val external num: unit => int = "globalThis.num"
@val external bool: unit => bool = "globalThis.bool"
external toAny: 'a => 'b = "%identity"
@get external length: 'a => int = "length"

type pair = {a: int, b: int}
type shape = Circle(int) | Dot

// A sequence under a `Some`: the body of an arrow is all of it.
let filterMapped = () =>
  [1, 2, 3]->Array.filterMap(x => Some({
    see(x)
    x + 1
  }))
let inArray = [x => Some({see(x); x + 1})]
let nested = () => [1]->Array.map(x => Some(Some({see(x); x + 1})))

// An object that is not used is an object, not a block.
let unusedObject = () => {
  ignore(Some({"a": num(), "b": num()}))
  num()
}
let unusedRecord = () => {
  ignore(Some({a: num(), b: num()}))
  num()
}
let unusedConstructor = () => {
  ignore(Some(Circle(num())))
  num()
}
let unusedVariant = () => {
  ignore(Some(#circle(num())))
  num()
}
let reservedField = () => {
  ignore(Some({"class": num()}))
  num()
}
let nestedObject = () => {
  ignore(Some({"a": {"b": num(), "c": num()}}))
  num()
}
let sameField = () => {
  ignore(Some({"a": {"a": num()}}))
  num()
}
let firstOfASequence = () => {
  ignore(
    Some({
      ignore(Some({"a": num(), "b": num()}))
      num()
    }),
  )
  num()
}
// These are right as OCaml writes them.
let oneField = () => {
  ignore(Some({"a": num()}))
  num()
}
let oneFieldNested = () => {
  ignore(Some({"a": {"b": num()}}))
  num()
}

// A power below a prefix operator, and a prefix operator on the left of one.
let negatedPower = (x: float, y: float) => -.(x ** y)
let zeroMinusPower = (x: float, y: float) => 0. -. x ** y
let powerOfNegated = (x: float, y: float) => (-.x) ** y
let negatedIntPower = (x: int, y: int) => -(x ** y)
let notPower = (x: bigint, y: bigint) => ~~~(x ** y)
let powerOfNot = (x: bigint, y: bigint) => (~~~x) ** y
let typeOfPower = (x: float, y: float) => typeof(x ** y)
let powerOfTypeOf = (x, y: float) => (toAny(typeof(x)): float) ** y
let awaitedPower = async (x: float, y: float) => await toAny(x ** y)
let typeOfMember = x => typeof(x)->length

// `in` binds as `<` does.
let hasInEither = (left, right, key) => Dict.has(bool() ? left : right, key)
let hasEitherKey = (dict, key) => Dict.has(dict, bool() ? key : "other")
let comparedWithHas = (dict, x: bool) => x < Dict.has(dict, "key")

// An arrow function that is an operand.
let sameFunction = (f: int => int) => toAny(f) === toAny(x => x + 1)
let functionLength = () => length((x, y) => x + y)
let functionLengthUnderSome = () => length(Some((x, y) => x + y))
let calledUnderSome = (toAny(Some(x => x + 1)): int => int)(1)
let typeOfFunction = () => typeof(Some(x => x + 1))
let functionOrNot = c => c ? Some(x => x + 1) : None

// The head of a loop.
let loopOver = (items: array<int>) =>
  for item of {see("start"); items} {
    see(item)
  }
let loopFrom = (from: int) =>
  for i in {see("start"); from} to 3 {
    see(i)
  }

// `in` in the head of a loop would make it a `for ... in`.
let countKeys = (dict: dict<int>, upTo: int) =>
  for i in Dict.has(dict, "k") ? 1 : 2 to upTo {
    see(i)
  }
let countToKeys = (dict: dict<int>) =>
  for i in 0 to Dict.has(dict, "k") ? 1 : 2 {
    see(i)
  }

// An unused object that is under no `Some`.
let unusedField = () => {
  let pair = {a: num(), b: num()}
  ignore(pair.a)
  num()
}

// A minus before a minus, and an external that is an operator.
let twiceNegated = (x: float) => 0 - toAny(-.x)
@val external typeName: 'a => string = "typeof"
let nameLength = x => typeName(x)->String.length
