type t<'a> = [#p('a) | #q('b) | #z] constraint 'a = array<'b>
let v: t<'a> = #z
let f = switch v { | #q("s") as x => x | y => y }
