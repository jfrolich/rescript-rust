- Type checker: the module type of a module in a `module rec` group keeps what the module names through the group.
  With `type t = Leaf | Node(M.t)` in `M`, the payload of `Node` in `module type of A.M` is `A.M.t`; it was taken for
  the `t` of the new module, so valid functors were refused and invalid ones accepted.
