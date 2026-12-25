// An unboxed constructor whose payload has type arguments is not the unboxed case: the error says it has a payload.
@unboxed type t = Arr(array<string>) | @as("x") X
let f = (v: t) => (v :> string)
