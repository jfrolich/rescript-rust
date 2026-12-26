// `Make(Arg).t` is `private array<Arg.t>`: the error says where the types
// under the private abbreviation differ.
module type T = (Arg: {type t}) => {
  type t = private array<Arg.t>
  let v: t
}
module Arg = {
  type t = int
}
module F = (Make: T) => {
  module M = Make(Arg)
  let v = (M.v :> array<string>)
}
