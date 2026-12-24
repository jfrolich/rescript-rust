// The expected type prints as the signature writes it, not as `l<'a>`.
type l<'a> = list<'a>
module M: {
  type t<'p> = 'x constraint 'p = list<'x>
  let u: t<_> => t<_>
} = {
  type t<'p> = 'x constraint 'p = l<'x>
  let u = x => x
}
