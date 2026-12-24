- Compare a type with its signature as OCaml does when a parameter has a
  constraint or the signature's type is private. A module whose type gave the
  arguments of a constraint in another order was accepted, and could use a
  value at the wrong type. Valid signatures with a renamed variable in a
  constraint, and private polymorphic variants or objects in an interface
  file, were refused.
