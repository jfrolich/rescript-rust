- Rust compiler: with the new checker, a value whose type keeps a variable that an abbreviation drops,
  `let v = Far.mk()` with `mk: unit => array<drop<'a>>`, no longer stops the build of the unit that reads it.
