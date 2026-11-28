// In an unboxed variant, a constructor with a non-string payload matches no polymorphic variant tag, not even its own name.
@unboxed type t = Int(int) | @as("x") X
let f = (v: [#Int]) => (v :> t)
