- Give the source column after a character outside ASCII in a source map as the OCaml compiler does.
- Do not map what is left of a function inlined from another module to its call.
- Merge two equal cases of a `switch` that differ only in the name of a variable where the OCaml compiler does, which
  decides the position the merged case has in the source map.
- Map an assignment in a `switch` on a constant where the OCaml compiler does, and only there.
