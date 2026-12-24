// Each use of a declared type below its own declaration repeats the
// parameters once the abbreviations in its arguments are expanded.
type key = string
type same<'a> = 'a
type second<'a, 'b> = 'b
type dropped<'a> = int

type rec tree<'k> = [#leaf('k) | #node(array<tree<key>>)] constraint 'k = string
let t: tree<string> = #node([#leaf("a")])

type rec forest<'k> = [#tree(grove<same<'k>>)]
and grove<'k> = array<forest<'k>>

type rec node<'k> = {"key": 'k, "next": array<node<second<int, 'k>>>}

type rec pair<'a, 'b> = (int, dropped<pair<'a, second<'a, 'b>>>)
