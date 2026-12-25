open Mocha
open Test_utils

// The callee sees how many arguments it gets. An omitted optional argument at
// the end is left out of the call, unless an earlier argument gives no value
// (`@ignore`, `unit`) or two (an event with a payload).
%%raw(`globalThis.countArguments = function () { return arguments.length; };`)

@val external plain: (~a: int, ~b: int=?, ~c: int=?) => int = "countArguments"
@val external constant: (~a: int=?, @as(3) _, ~b: int=?) => int = "countArguments"
@val external ignored: (~a: int, @ignore int, ~c: int=?) => int = "countArguments"
@val external ignoredFirst: (~a: int=?, @ignore int, ~c: int=?) => int = "countArguments"
@val external withUnit: (int, unit, ~b: int=?) => int = "countArguments"
@val external lastUnit: (~a: int=?, ~b: int=?, unit) => int = "countArguments"
@val external event: (@string [#close(int) | #open_(int)], ~c: int=?) => int = "countArguments"

@val
external eventLast: (~z: int=?, @string [#close(int) | #open_(int)]) => int = "countArguments"

@val
external balanced: (@ignore int, @string [#close(int) | #open_(int)], ~c: int=?, ~d: int=?) => int =
  "countArguments"

let dynamic = (~c=?) => ignored(~a=1, 2, ~c?)

describe(__MODULE__, () => {
  test("one value for each argument", () => {
    eq(__LOC__, plain(~a=1), 1)
    eq(__LOC__, plain(~a=1, ~c=3), 3)
    eq(__LOC__, plain(~a=1, ~b=2), 2)
    eq(__LOC__, constant(), 2)
  })
  test("an ignored argument", () => {
    eq(__LOC__, ignored(~a=1, 2), 2)
    eq(__LOC__, ignored(~a=1, 2, ~c=3), 2)
    eq(__LOC__, ignoredFirst(5), 2)
    eq(__LOC__, dynamic(), 2)
  })
  test("a unit argument", () => {
    eq(__LOC__, withUnit(1, ()), 2)
    eq(__LOC__, lastUnit(), 2)
    eq(__LOC__, lastUnit(~a=1, ()), 2)
  })
  test("an event with a payload", () => {
    eq(__LOC__, event(#close(1)), 3)
    eq(__LOC__, eventLast(#close(1)), 3)
  })
  test("one argument without a value and one with two", () => {
    eq(__LOC__, balanced(1, #close(2)), 2)
    eq(__LOC__, balanced(1, #close(2), ~d=4), 4)
  })
})
