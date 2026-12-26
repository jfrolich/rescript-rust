// Private open rows in a recursive group: the row types of the group are
// declared before all its types, so `u` and `w` stand between `t` and its row.
module M: {
  type rec u = private [> #C(t)]
  and w = {x: t, y: u}
  and t = private [> #A | #B(int)]
  let w: w
} = {
  type rec u = [#C(t) | #D]
  and w = {x: t, y: u}
  and t = [#A | #B(int) | #E]
  let w = {x: #B(2), y: #C(#E)}
}

// A functor applied where it is written. The type of `get` keeps a name of the
// parameter, which nothing binds outside.
module Nested = {
  module Direct = (
    (
      M: {
        type t = private [> #a]
        let v: t
      },
    ) => {
      let get = () => (M.v :> [> #a])
    }
  )({
    type t = [#a | #b]
    let v: t = #b
  })
}

module Argument: {
  type t<'a> = private [> #a('a)]
  let mk: 'a => t<'a>
} = {
  type t<'a> = [#a('a) | #b]
  let mk = x => #a(x)
}

// Here the argument of the row is what names the parameter.
include (
  (
    X: {
      type e
      let e: e
    },
  ) => {
    let named = () => (Argument.mk(X.e) :> [> #a(X.e)])
  }
)({
  type e = int
  let e = 4
})
