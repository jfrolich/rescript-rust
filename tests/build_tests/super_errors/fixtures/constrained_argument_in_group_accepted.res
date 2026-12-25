// The argument of a constrained parameter is a member of the group.
type box<'a> = {v: 'a} constraint 'a = array<'b>
module M = {
  type int_box<'a> = {i: 'a} constraint 'a = int
}
type rec a = box<b>
and b = array<c>
and c = int
and r = {boxes: array<box<b>>, i: M.int_box<c>}
and v = V(box<b>) | I({i: M.int_box<c>})
let r = {boxes: [{v: [1]}], i: {i: 2}}
