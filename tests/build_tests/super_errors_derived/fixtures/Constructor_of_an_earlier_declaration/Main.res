// The constructor `A` is the one of `wide`, the first declaration of the group that
// has it, so the match of the encoder misses a case. Warnings 30 and 41 would say
// that the name is shared, and 41 alone keeps a declaration from its plan.
@@warning("-30-41")

type wide = A(int) | B

@spice.encode
and narrow = A(int)
