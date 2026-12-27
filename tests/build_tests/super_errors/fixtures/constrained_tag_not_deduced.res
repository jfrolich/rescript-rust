// The constraint of `atLeast` leaves `#B` of `'b` optional, so nothing gives `'r`.
type atLeast<'a> constraint 'a = [> #A]

type node<'b> = Node(atLeast<'b>, 'r) constraint 'b = [< #A | #B('r)]
