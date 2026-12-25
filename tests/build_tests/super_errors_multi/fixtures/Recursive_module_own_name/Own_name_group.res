module rec M: {
  type t = Leaf(string) | Node(M.t)
  let show: t => string
} = {
  type t = Leaf(string) | Node(M.t)
  let show = x =>
    switch x {
    | Leaf(s) => s
    | Node(n) => M.show(n)
    }
}
