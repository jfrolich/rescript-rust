// What follows an empty body keeps its line, and a function in a function is
// marked before its name.
@val external use: 'a => unit = "use"
external asBool: int => bool = "%identity"

let empty = () => ()

let afterEmpty = x => use(x)

let directive = @directive("'use server'") () => ()

let twoDirectives = @directive("'use a'; 'use b'") () => ()

let method = @this (self: int) => use(self)

let methodEmpty = @this (_: int) => ()

let outer = () => {
  let inner = x => {
    use(x)
    use(1)
  }
  let nothing = () => ()
  use(inner)
  use(inner)
  use(nothing)
  use(nothing)
  while asBool(1) {
    use(inner)
  }
}

use(outer)
