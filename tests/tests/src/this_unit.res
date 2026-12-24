// Methods whose `this` is a unit, a wildcard or unused, and methods with the
// body of a runtime function: `this` is a parameter that is not printed, and a
// method is never replaced by the function it calls. (`@this` with a pattern
// is an error, see `super_errors/fixtures/bs_this_simple_pattern.res`.)

external use: 'a => unit = "use"
external num: unit => int = "num"
type r = {a: int, b: int}
let unit_ = @this (_: unit) => 1
let unitUsed = @this (x: unit) => use(x)

let unitTwice =
  @this (_: unit) => {
    use(1)
    num()
  }

let unitThen = @this (_: unit, a, b) => a + b
let unitThenUnit = @this (_: unit, _: unit) => 1
let wildcard = @this (_: int) => 1
let wildcardThen = @this (_: string, a) => a + 1
let innerWildcard = () => use(@this _ => 1)
let self = @this self => self + 1

let inner = () => {
  let f = @this (_: unit) => num()
  use(f)
}

let argument = () => use(@this (_: unit) => num())

let argumentUsed = () =>
  use(@this (x: unit) => {
    use(x)
    num()
  })

let nested = @this (x: unit) => @this (_: unit) => use(x)
let asyncUnit = @this async (_: unit) => num()
let eta = @this (x: float) => Math.floor(x)
let etaInt = @this (x: array<int>) => x->Array.length
let etaTwo = @this (x: int, y: int) => Primitive_int.min(x, y)
let etaCompare = @this (x: r, y: r) => x == y
let etaMin = @this (x: string, y: string) => min(x, y)
let etaHash = @this (x: string, y: string) => compare(x, y)
