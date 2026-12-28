// The tags of a binding's type are in order, whatever is beside it in its module; those of a
// declared type and of a tag with an argument are as OCaml has them.
module Own = {
  module In = {
    let one = 1
  }
}
module Aliased = {
  @genType let tags = (x: [#z | #b | #a]) => x
  module Near = Own.In
}
module Alone = {
  @genType let tags = (x: [#z | #b | #a]) => x
}
module Inner = {
  @genType type t = {tags: [#z | #b | #a]}
  module Of = {
    @genType let tags = (x: [#z | #b | #a]) => [x]
    @genType let list = (x: [#z | #b(int) | #a]) => [x]
    module Near = Own.In
  }
}
