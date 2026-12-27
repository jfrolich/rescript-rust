- Rust compiler: with the new checker, the typed tree takes the path of a value of another unit from what the
  checker resolved. The unit's environment no longer opens `Pervasives`, `Stdlib` and the command line's modules.
