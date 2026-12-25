// The parameter is named after a variable below one constructor, not two.
type t = A(int) | B(int)

@@warning("-8")

let one = (Some(v): option<int>) => v
let two = (Some(A(v)): option<t>) => v
let alias = (Some(A(_) as v): option<t>) => v
let tuple = (Some((v, _)): option<(int, int)>) => v
