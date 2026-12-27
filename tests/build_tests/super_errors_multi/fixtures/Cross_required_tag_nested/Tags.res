module M = {
  type q = [#A | #B]
  type s<'x> constraint 'x = [> #A]
  type n<'b> = s<[< q] as 'b>
}
include M
