type t = private [> #A(bool)]
type o = private {.."m": bool}
type p<'a> = 'x constraint 'a = ('x, 'y)
