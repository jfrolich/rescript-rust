// The modules called `Exception_unit` below are not the unit of that name:
// its `Sub` is an alias of another unit, theirs are their own.
include Exception_unit

let ofUnit = x =>
  switch x {
  | Exception_unit.Sub.Boom(s) => "unit " ++ s
  | _ => "other"
  }

let ofLocal = {
  module Exception_unit = {
    module Sub = {
      exception Boom(string)
    }
  }
  let read = x =>
    switch x {
    | Exception_unit.Sub.Boom(s) => "local " ++ s
    | _ => "other"
    }
  [read(Exception_unit.Sub.Boom("1")), read(Exception_unit_target.Boom("2"))]
}

module Read = (
  Exception_unit: {
    module Sub: {
      exception Boom(string)
    }
  },
) => {
  let read = x =>
    switch x {
    | Exception_unit.Sub.Boom(s) => "argument " ++ s
    | _ => "other"
    }
}
module Argument = {
  module Sub = {
    exception Boom(string)
  }
}
module ReadArgument = Read(Argument)
