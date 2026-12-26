// The constraint makes `'a` the variant `c` stands for, which has its name.
module M = {type c<'a, 'b> = 'a constraint 'a = [#p('b) | #q]}
let f = (p: M.c<[#p(int) | #q], int>): string => p
