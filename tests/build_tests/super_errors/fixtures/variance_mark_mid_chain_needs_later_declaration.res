type rec a<'p> = A(m<list<'p>>)
and m<+'a> = M(b<'b>) constraint 'a = list<'b>
and b<'x> = B(c<'x>)
and c<'x> = C('x => unit)
