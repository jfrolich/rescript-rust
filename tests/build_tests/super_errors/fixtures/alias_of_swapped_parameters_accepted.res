// A type of the group and its expansion under one alias, the parameters
// swapped: matching the use with its declaration expands the declaration's own
// type before it changes the level of its parameters.
type rec pair<'q, 'r> = ('q, 'r)
and both<'p, 's> = (pair<'p, 's> as 'x, ('s, 'p) as 'x)
