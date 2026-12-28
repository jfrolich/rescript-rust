type t = {x: int}
type other = {y: int}
type s<'x> constraint 'x = [< #A(t) | #C]
type n<'b> = {f: s<[< #A(t) | #C] as 'b>, g: 'b}
