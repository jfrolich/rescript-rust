// The use in `t1` is an instance once `t2<int>` has been expanded in it, so
// the first error is the cycle of `t3`.
type t0
type rec t1 = t2<t0>
and t2<'a> = t1 constraint 'a = int
and t3<'a> = t2<int>
