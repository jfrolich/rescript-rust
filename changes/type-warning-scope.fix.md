- Apply `@warning`, `@warnerror` and `@ppwarning` written on a type, on a tag of a polymorphic variant or on a field of
  an object type.
- Report a deprecated type in an external with a relative path once, and not when `@warning("-3")` on the external turns
  it off.
- Report an unused attribute beside `@inline`, as in `@as("k") @inline let x = 1`.
- Report one syntax error, not two, for an unexpected bracket in a parameter list, such as `(<a>) => 1`.
