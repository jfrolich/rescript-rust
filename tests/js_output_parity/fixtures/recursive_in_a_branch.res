// The statements after a `let rec` in a branch assign the result of the
// conditional or the switch itself.
@val external use: 'a => unit = "use"
@val external num: unit => int = "num"

type shape = Point | Line(int) | Box(int, int)

let conditional = (test, shape) =>
  use(
    test
      ? {
          let rec down = n => n > 1 ? down(n - 1) : num()
          use(down(3))
          switch shape {
          | Point => num()
          | Line(length) => length
          | Box(width, _) => width
          }
        }
      : {
          use(1)
          2
        },
  )

let switched = shape =>
  use(
    switch shape {
    | Point =>
      let rec down = n => n > 1 ? down(n - 1) : num()
      use(down)
      try down(3) catch {
      | _ => 4
      }
    | Line(length) =>
      let rec even = n => n == 0 || odd(n - 1)
      and odd = n => n != 0 && even(n - 1)
      even(length) ? num() : length
    | Box(_, _) => 5
    },
  )

let declared = shape => {
  let result = {
    let rec down = n => n > 1 ? down(n - 1) : num()
    use(down)
    switch shape {
    | Point => {
        use(6)
        num()
      }
    | Line(length) => length
    | Box(_, height) => height
    }
  }
  use(result)
  result
}
