// Both read the same constant: OCaml still gives the export its own binding.
include Same_name_export_lib.Other
module M = {
  let k = Same_name_export_lib.Other.k
}
