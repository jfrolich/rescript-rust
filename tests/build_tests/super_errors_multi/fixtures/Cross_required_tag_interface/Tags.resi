type q<'r> = [#A | #B('r)]
type s<'a> constraint 'a = [> #A]
type n<'r, 'b> = N(s<[< q<'r>] as 'b>)
