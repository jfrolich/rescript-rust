module type S = {
  type rec u<'a, 'b> = X('b => 'a): u<'a, 'a> | Y('a => 'b): u<'b, 'a>
}
type rec u<'a, 'b> = X('b => 'a): u<'a, 'a> | Y('a => 'b): u<'b, 'a>
module type T = S with type u<'a, -'b> = u<'a, 'a>
