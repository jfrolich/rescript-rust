// The type of `x` keeps `X.e` as an argument, which has no name outside.
module A = (
  (
    X: {
      type e
      let e: e
    },
  ) => {
    let x = (Rows.M.mk(X.e) :> [> #a(X.e)])
  }
)({
  type e = int
  let e = 1
})
