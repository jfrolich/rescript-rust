# Where GenType's output differs from OCaml's on purpose

GenType's output is OCaml's byte for byte. Nothing enters this list without a
decision of its own; a difference that is not in it is a defect.

1. *A dependency with two source files whose names differ after the first dot.*
   GenType finds the directory of a dependency's module by the name up to its
   first dot, so `Plain.res` and `Plain.test.res` are both `Plain`. OCaml puts
   both in one map in the order `Sys.readdir` gives them, and the last stays
   (`compiler/gentype/module_resolver.ml:83`, `dependency_module_dirs`, and
   `:145`). That order is the file system's. Here the file without a second dot
   is the module, always; a source can name no other
   (`the_first_dependency_and_the_name_without_a_dot_come_first`).

   The dependency `plain` has `src/nested/deep/Plain.res` with
   `type free = {q: int}` and `src/nested/Plain.test.res`; the project has

   ```rescript
   @genType let g = (x: Plain.free) => x
   ```

   OCaml on APFS wrote the directory of the test file, in which there is no
   `Plain`; here it is that of `Plain.res`:

   ```ts
   import type {free as Plain_free} from 'plain/src/nested/Plain.gen'; // OCaml
   import type {free as Plain_free} from 'plain/src/nested/deep/Plain.gen'; // here
   ```
