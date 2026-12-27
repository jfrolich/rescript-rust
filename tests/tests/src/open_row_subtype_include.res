// The checker stops at the `include`, after types with open rows below their
// parameters.
module Events = {
  let name = "data"
}

type tty = [#Tty]
type kind<'r> = [Open_row_subtype.readable<'r> | tty]
type subtype<'r, 'ty> = Open_row_subtype.subtype<[> kind<'r>] as 'ty>
type supertype<'r, 'ty> = Open_row_subtype.subtype<[< kind<'r>] as 'ty>
type t = Open_row_subtype.subtype<kind<int>>
include Events
