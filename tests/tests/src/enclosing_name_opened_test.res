// An alias that an `open` brings into scope is included, and is the argument
// of a functor. Its target has to be the library's module: `first` is the
// first name of this unit, as `Inner` is of the library.
let first = 40

module Read = (
  P: {
    let v: int
  },
) => {
  let read = P.v
}

module Opened = {
  open Enclosing_name_opened_lib
  module Included = {
    include Same
  }
  module Applied = Read(Same)
}

// `Unit` beside `Part`: a unit with an alias still gives its own modules.
module Beside = {
  module Part = Enclosing_name_opened_lib.W
  module Unit = Enclosing_name_opened_lib
}
module Reached = {
  include Beside.Part.Deep
}

Console.log2(first, Opened.Included.v)
Console.log2(Opened.Applied.read, Reached.v)
