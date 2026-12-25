// A template without interpolations may be read twice or later, like a string.
// One with interpolations may run code, so it is evaluated once, in its place.
type reader
type event = [#close(string) | #line(string)]
@send external on: (reader, @string [#close(string) | @as("ln") #line(string)]) => reader = "on"
external event: string => event = "%identity"
@val external log: 'a => string = "log"
@val external two: ('a, 'b) => int = "two"
type r = {mutable k: int}

let called = (reader, x) => reader->on(event(`a${log(x)}`))
let interpolated = (reader, x: string) => reader->on(event(`a${x}`))
let literal = reader => reader->on(event(`ab`))
let held = (r: r, g) =>
  two(
    r.k,
    {
      let y = `ab`
      g(y)
        ? y
        : {
            r.k = 1
            y
          }
    },
  )
