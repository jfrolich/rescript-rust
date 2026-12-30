let {contents: x} as record = {contents: 1}
let _ as anything = 2
let (1 | _) as either = 3
let #a as tag = #a
let (first, second) as both = (4, 5)

// These can fail, but their values are known.
let some = () => Some(6)
let Some(six) as option = some()
let (Some(_) as inner) as outer = some()
let [seven, eight] as array = [7, 8]

// Below the top level a pattern may fail, with or without an alias.
let local = (option: option<int>) => {
  let Some(y) as whole = option
  (y, whole)
}

module Inner = {
  let Some(x) as whole = Some(10)
}
