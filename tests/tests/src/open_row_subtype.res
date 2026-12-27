// Parameters that are open objects and variants, with another parameter below
// them.
type stream = [#Stream]
type readable<'r> = [stream | #Readable('r)]
type subtype<'ty> constraint 'ty = [> stream]

module Readable = {
  type kind<'r> = [readable<'r>]
  type t = subtype<kind<int>>
  type supertype<'r, 'ty> = subtype<[< kind<'r>] as 'ty>
  type subtype<'r, 'ty> = subtype<[> kind<'r>] as 'ty>
}

type named<'r, 'ty> = subtype<[> readable<'r>] as 'ty>
type closed = named<string, [readable<string> | #Tty]>
type sized<'a> = array<'b> constraint 'a = {.."size": 'b}
type sizes = sized<{"name": string, "size": int}>
type options<'r, 'ty> = {input: named<'r, 'ty>, output?: named<'r, 'ty>}

let first = (stream: closed) => {input: stream}
let sizes: sizes = [1, 2]
