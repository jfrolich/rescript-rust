// The parameter is the type `ph<'a>`, and the field holds an equal one that is
// not the same node: the field uses the parameter and not its `'a`.
type ph<'x>
type t<+'p> = {x: ph<'a>} constraint 'p = ph<'a>

let get = (t: t<ph<int>>): ph<int> => t.x
