type pair<'a, 'b> = {first: 'a, second: 'b}
type text = string
type constrained<'a> = array<'a> constraint 'a = int
module Inner = {
  type deep<'x> = array<'x>
  type base = A | B
  type fixed<'ty> constraint 'ty = base
  type held<'ty> = {x: 'ty} constraint 'ty = base
}
module Same = Inner
