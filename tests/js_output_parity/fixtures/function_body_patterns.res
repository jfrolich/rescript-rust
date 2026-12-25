// How a function and a loop with little in them are printed: js_dump.ml,
// `pp_function`, `function_body`, `print_directive` and `While`.
@val external use: 'a => unit = "use"
@val external num: unit => int = "num"
external asBool: int => bool = "%identity"

// An arrow function that only returns `undefined` is `{}`, without its
// directive. A declaration keeps the directive, above an empty line.
let handlers = [@directive("'use server'") () => (), () => ()]
let asyncHandlers = [@directive("'use server'") async () => (), async () => ()]
let nones = [@directive("'use server'") (): option<int> => None]
use(@directive("'use server'") () => ())
use(@directive("'use server'") x => use(x))
let declared = @directive("'use server'") () => ()
let declaredAsync = @directive("'use server'") async () => ()
let declaredNone = @directive("'use server'") (): option<int> => None
// Letters outside ASCII are written as they are.
let named = @directive("'usé ☃'") () => num()
use(@directive("'usé'") () => num())
let empty = () => ()
let local = () => {
  let f = @directive("'use server'") () => ()
  let g = () => ()
  use(f)
  use(f)
  use(g)
  use(g)
}

// `let self = this` follows the directive and ends its line.
let method = @this (self: int) => use(self)
let methodEmpty = @this (_: int) => ()
let methodDirective = @directive("'use server'") @this (self: int) => use(self)
let methodDirectiveEmpty = @directive("'use server'") @this (_: int) => ()
let methods = [@directive("'use server'") @this (self: int, x: int) => use((self, x))]
let methodsEmpty = [@directive("'use server'") @this (_: int) => ()]

// The integer 1 is `true` as the condition of a loop, and only there.
let forever = () =>
  while asBool(1) {
    use(1)
  }
let foreverEmpty = () => {
  while asBool(1) {
    ()
  }
}
let other = () => {
  while asBool(2) {
    use(2)
  }
  if asBool(1) {
    use(1)
  }
}

// The functions of a record that is taken apart are declarations.
type record = {onOpen: int => unit, count: int, onClose: int => int}
{
  let record = {
    onOpen: x => {
      use(x)
      use(1)
    },
    count: num(),
    onClose: x => {
      use(x)
      num()
    },
  }
  use(record)
  use(record.onOpen)
  use(record.count)
}
