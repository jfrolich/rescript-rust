module type S = {
  type rec t<+'a> = T(u<'b>) constraint 'a = list<'b>
  and u<'x> = U('x => unit)
}
