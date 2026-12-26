// The two uses differ, so each is expanded. The variant keeps the name `c`
// gives it through its constraint.
module M = {type c<'a, 'b> = 'a constraint 'a = [#p(int) | #q]}
external p: M.c<[#p(int) | #q], string> = "p"
external q: M.c<[#p(int) | #q], int> = "q"
let both = [p, q]
let r: array<string> = both
