- A spread in the inline record of a constructor is expanded in an interface, a module
  type and the parameter of a functor too: with `type r = {a: int}` and
  `type v = X({...r, b: int})` in both files, a `.res` was refused as not being what its
  `.resi` says.
