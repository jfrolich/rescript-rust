// A use of a value of another unit does not name its type for later uses.
module Hidden: {
  let use: ((int, string)) => unit
} = {
  type t = (int, string)
  let use = (y: t) => State.pair.contents = Some(y)
}
let first = switch State.pair.contents {
| Some((x, _)) => x + 1
| None => 0
}

module Abstract: {
  type t
  let y: t
  let use: unit => unit
} = {
  type t = (int, string)
  let y: t = (1, "a")
  let use = () => State.pair.contents = Some(y)
}
module Same: {
  let pair: ref<option<(int, string)>>
} = {
  let pair = State.pair
}

type numbers = list<int>
let use = (y: numbers) => State.numbers.contents = Some(y)
let clash: int = State.numbers
