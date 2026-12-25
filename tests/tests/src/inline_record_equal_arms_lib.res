// The variants of `inline_record_equal_arms_test`, which reads them in another unit.
type t =
  | Aa({s: string, id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string})
  | Bb({s: string, id: string})
  | Cc({s: string, id: string, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string})
  | N(int)

type cell =
  | K({mutable n: int, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string})
  | L({mutable n: int, z0: string, z1: string, z2: string, z3: string, z4: string, z5: string, z6: string, z7: string, z8: string, z9: string, z10: string})
  | O(int)
