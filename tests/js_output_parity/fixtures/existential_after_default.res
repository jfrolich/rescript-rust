// A default before a parameter that binds an existential.
type rec k = K('a, 'a => int): k
type box = {k: k}

let first = (~d=1, K(v, h)) => h(v)
let labelled = (~d=1, ~e=2, y, ~l as K(v, h)) => (d, e, y, h(v))
let record = (~d=switch Some(1) { | Some(n) => n | None => 0 }, {k: K(v, h)}) => (d, h(v))
let both = (K(w, i), ~d=((K(v, h)) => h(v))(K(2, x => x)), K(v, h)) => (i(w), d, h(v))
