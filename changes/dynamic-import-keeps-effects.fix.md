- A module that is used statically and also imported dynamically keeps its static
  import when the static use is removed as unused, if the static use comes first
  in the order of compilation, as with the OCaml compiler. Its toplevel effects
  then run at the start. Otherwise it is loaded by the dynamic import only.
