type t0 = bool

type t2<'p0> = array<'p0> constraint 'p0 = t0

type l<'b> = list<'b>

type t4<'p> = 'b constraint 'p = l<'b>
