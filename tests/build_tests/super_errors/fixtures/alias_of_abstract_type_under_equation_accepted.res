// `k<a>` is `a`, so a branch that uses `x` as it is does not need the equation.
type rec w<_> = I: w<int> | J: w<string>
type k<'p> = 'p
let f = (type a, w: w<a>, x: k<a>): k<a> =>
  switch w {
  | I => x
  | J => x
  }
