- A module that is imported dynamically and also used statically keeps its
  static import when the static use is removed as unused, as with the OCaml
  compiler, so its toplevel effects run in the same place.
