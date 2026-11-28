module type S = {
  type rec c<'x> = C('x => unit)
  and b<'x> = B(c<'x>)
  and m<+'a> = M(b<'b>) constraint 'a = list<'b>
  and a<'p> = A(m<list<'p>>)
}
