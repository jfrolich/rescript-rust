// The constructors have different results.
type e<_> = ..
module M: {
  type e<_> += A: e<int>
} = {
  type e<_> += A: e<string>
}
