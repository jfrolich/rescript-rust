// The body of `t0` is copied with a memo of its own: both `t0` in it are the
// same type, so the group is cyclic at `t0`.
type rec t0 = t1<t1<t0, t0>, array<t0>>
and t1<'a, 'b> = option<t0> constraint 'a = 'b
