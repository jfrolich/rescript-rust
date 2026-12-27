- Rust compiler: the new checker no longer reads a constructor, a label, an `open` or an alias through a module whose
  type is a named module type, whose types it named by a path that does not exist. Such a unit takes the old road.
