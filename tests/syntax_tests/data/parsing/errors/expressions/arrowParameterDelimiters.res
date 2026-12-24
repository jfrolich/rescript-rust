// An unexpected opening delimiter in a parameter list is skipped with its closer.
let v = (<a>) => 1

let w = (a, <b, c>) => a

let x = (. <a>, ~b) => b

let y = 1
