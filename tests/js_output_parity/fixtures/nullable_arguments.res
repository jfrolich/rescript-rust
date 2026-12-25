// The conversion of a nullable value as the argument of a function that is
// inlined and reads it more than once, or later: it is bound like any other.
@val external log: 'a => unit = "log"
@val external nu: int => Null.t<int> = "id"
@val external nl: int => Nullable.t<int> = "id"
let pair = x => {
  let g = (o, p) => (o, p, o)
  g(nu(x)->Null.toOption, nl(x)->Nullable.toOption)
}
let object = x => {
  let g = o => {"k": o, "l": o}
  g(nl(x)->Nullable.toOption)
}
let closure = x => {
  let g = o => () => o
  g(nl(x)->Nullable.toOption)
}
let read = x => {
  let g = o => {
    log(o)
    switch o {
    | Some(y) => y + 1
    | None => 0
    }
  }
  g(nl(x)->Nullable.toOption)
}
let equal = x => {
  let g = o => o == Some(1)
  (g(nl(x)->Nullable.toOption), g(nl(x)->Nullable.toOption))
}
let defaults = x => {
  let g = o => (o->Option.getOr(1), o->Option.getOr(2))
  g(nl(x)->Nullable.toOption)
}
let known = x => {
  let g = (o, p) => (o, p, o)
  g(x->Null.toOption, x->Null.toOption)
}
