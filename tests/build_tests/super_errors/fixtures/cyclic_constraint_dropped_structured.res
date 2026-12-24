// The abbreviation drops its parameter, and `t2` is no pair.
type rec t1<'a> = int constraint 'a = ('x, 'y) and t2 = t1<t2>
