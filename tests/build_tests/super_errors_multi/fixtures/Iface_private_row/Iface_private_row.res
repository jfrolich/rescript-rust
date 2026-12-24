type t = [#A(bool) | #B]
type o = {"m": bool, "n": int}
type p<'a> = 'x constraint 'a = ('y, 'x)
