- Type checker: `module type of A.M` works when `A` is an alias of a module that has the name of its file.
- Type checker: a module inside another file can no longer be named as if it were a file of its own. With
  `module M2 = M1` in `Dep.res`, `M1.x` in another file was accepted after a use of `Dep.M2`; such programs are now
  refused, as by the OCaml compiler.
