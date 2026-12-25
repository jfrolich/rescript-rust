type pair<'a, 'b> = {left: 'a, right: 'b}
type swapped<'b, 'a> = pair<'a, 'b>
type right<'b> = {right: 'b}

let f = ({left, ...right<string> as rest}: swapped<int, string>) => rest
