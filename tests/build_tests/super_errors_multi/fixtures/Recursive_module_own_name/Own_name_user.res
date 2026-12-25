module F = (X: module type of Own_name_group.M) => {
  let f = (x: X.t) =>
    switch x {
    | X.Leaf(s) => s
    | X.Node(n) => X.show(n)
    }
}
