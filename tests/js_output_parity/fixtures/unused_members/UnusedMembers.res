// A member of another module leaves nothing when it is unused, and neither
// does a flat `make`; a member of a module inside it stays, as in OCaml.
@val external g: unit => unit = "g"
@val external n: unit => int = "n"
let ofTheModule = c => {
  ignore({
    g()
    Members.pair
  })
  ignore({
    g()
    Members.one
  })
  if c {
    ignore({
      g()
      Members.v
    })
  } else {
    ignore(n())
  }
}
let nested = c => {
  if c {
    ignore({
      g()
      Members.A.w
    })
  } else {
    ignore({
      g()
      Members.A.pair
    })
  }
  if c {
    ignore({
      g()
      Members.A.B.make
    })
  } else {
    ignore({
      g()
      Members.A.B.x
    })
  }
  g()
}
@val external two: ('a, 'b) => int = "two"
let inAnArgument = () =>
  two(
    {
      g()
      ignore({
        g()
        Members.A.w
      })
      n()
    },
    3,
  )
let inATest = () =>
  if {
    ignore({
      g()
      Members.A.w
    })
    n() > 1
  } {
    g()
  }
