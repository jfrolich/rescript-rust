module type S = {
  type rec g<'a> = A('a => int): g<'a> | B(int): g<int>
}
type rec g<'a> = A('a => int): g<'a> | B(int): g<int>
module type T = S with type g<+'a> = g<'a>
