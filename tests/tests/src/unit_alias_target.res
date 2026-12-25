type t = Named(string)
type wrapped = {inside: t}
let show = (Named(s)) => s
