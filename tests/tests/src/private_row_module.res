type hidden = [#A | #B(int) | #C]

module M: {
  type t = private [> #A | #B(int)]
  let a: t
  let b: t
  let c: t
} = {
  type t = hidden
  let a = #A
  let b = #B(2)
  let c = #C
}

module M_hidden = {
  type t = M.t
  let v = M.c
}

include M
