type pair<'a, 'b> = {first: 'a, second: 'b}
type text = string
type constrained<'a> = array<'a> constraint 'a = int
module Inner = {
  type deep<'x> = array<'x>
}
module Same = Inner
