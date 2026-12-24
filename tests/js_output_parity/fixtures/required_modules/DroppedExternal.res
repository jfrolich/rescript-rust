// The import of `foo` has no reference left, so it does not shadow the global.
@module("foo") external value: int = "value"
@val external global: int = "Foo"
@val external log: 'a => unit = "console.log"
let _ = value
log(global)
