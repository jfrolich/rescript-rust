// A module with a private open row, reached through an alias inside a module.
module Source = {
  module Inner = {
    type kind = First | Second
    let value = Second
  }
  type row = private [> #a]
}
module Holder = {
  module Same = Source
}
module Alias = Holder.Same

let isSecond = (kind: Alias.Inner.kind) =>
  switch kind {
  | First => false
  | Second => true
  }
let result = isSecond(Source.Inner.value) && isSecond(Holder.Same.Inner.value)
