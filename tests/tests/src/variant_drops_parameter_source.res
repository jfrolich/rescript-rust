// `tag` has a parameter that its variant drops.
type tag<'a> = [#T(int)]
let rec make = (n): tag<'a> => n > 0 ? make(n - 1) : #T(n)
let pair = (n): (tag<'a>, int) => (make(n), n)
