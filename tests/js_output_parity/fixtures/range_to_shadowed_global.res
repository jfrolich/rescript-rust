// A parameter or a local with the name of a global makes the global print as
// `globalThis.location`, which a loop computes once, before its first turn.
@val external w: int => unit = "w"
@val external g: int = "location"

let up = location => {
  for x in 0 to g {
    w(x + location)
  }
}

let down = () => {
  let location = g
  for x in location downto g {
    w(x + location)
  }
}

let nested = location => {
  for x in 0 to g {
    for y in x to g {
      w(x + y + location)
    }
  }
}

let plain = () => {
  for x in 0 to g {
    w(x)
  }
}
