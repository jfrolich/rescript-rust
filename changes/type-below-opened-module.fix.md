- Rust compiler: an error about a type in a module of an opened module no longer adds the type's name in
  another unit, `P.Copy.Shape.t (defined as Origin.Shape.t)`. It is reported as without the `open`.
