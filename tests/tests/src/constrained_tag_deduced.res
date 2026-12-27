// The constraint of `atLeast` makes `#B` of `'b` required, so `'b` gives `'r`.
type atLeast<'a> constraint 'a = [> #B('x)]

type node<'b> = Node(atLeast<'b>, 'r) constraint 'b = [< #A | #B('r)]

let payload = (Node(_, value): node<[#A | #B(int)]>) => value + 1
