// The first argument of the result is found again in the second.
type rec g<+'a, 'b> = A('a): g<'a, 'a>
