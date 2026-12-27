module Source = {
  type used = Used
  type row = private [> #a]
}
module Holder = {
  module Same = Source
}
module Other = {
  type other = Other
}

module First = {
  // Used, and no warning: `Used` comes from it.
  open Holder.Same
  let value: Source.used = (Used: used)
}
module Second = {
  open Other
  let value = 1
}
