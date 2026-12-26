// The row can still take tags away, so it does not have the name of `c`.
module M = {type c<'a> = 'a constraint 'a = [< #a | #b(int)]}
let f = (p: M.c<[#a | #b(int)]>): string => p
