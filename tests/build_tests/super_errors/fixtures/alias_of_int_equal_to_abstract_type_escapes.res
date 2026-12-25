// The constraint of `k` makes `i` equal to `a`, which holds in this branch
// only: `array<i>` may not leave it, as `array<int>` may not.
type rec w<_> = I: w<int> | J: w<string>
type i = int
type k<'p> = array<'p> constraint 'p = i
let f = (type a, w: w<a>) =>
  switch w {
  | I => ([1]: k<a>)
  | J => [2]
  }
