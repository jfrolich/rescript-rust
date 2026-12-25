module Forward = {
  type rec a<'p> = A(m<list<'p>>)
  and m<+'a> = M(b<'b>) constraint 'a = list<'b>
  and b<'x> = B(c<'x>)
  and c<'x> = C('x)

  let coerce = (x: m<list<int>>) => (x :> m<list<int>>)
}

module Reversed = {
  type rec c<'x> = C('x)
  and b<'x> = B(c<'x>)
  and m<+'a> = M(b<'b>) constraint 'a = list<'b>
  and a<'p> = A(m<list<'p>>)
}

module type S = {
  type rec a<'p> = A(m<list<'p>>)
  and m<+'a> = M(b<'b>) constraint 'a = list<'b>
  and b<'x> = B(c<'x>)
  and c<'x> = C('x)
}

module Sig: S = Forward
let value = Forward.M(B(C(1)))
