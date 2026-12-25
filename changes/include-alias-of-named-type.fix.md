- Type checker: after `include M`, a module can be named through an alias that the named module type of `M`
  declares (`module type S = {module In = A}`, then `module Sub = In.B`), also in a module type.
