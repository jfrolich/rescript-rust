// `get` keeps a type of the parameter, which has no name outside.
module H = (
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
