// A type of the scope, no module's: its variant has no name.
type c<'a> = 'a constraint 'a = [#a]
let f = (p: c<[#a]>): string => p
