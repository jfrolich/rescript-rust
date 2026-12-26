let once = p => Counter.sum(p, 1)
let twice = (p, q) => (Counter.sum(p, 1), Counter.sum(q, 2))
let inCallback = (p, items) => {
  let first = Counter.sum(p, 0)
  items->Array.map(item => Counter.sum(item, first))
}
let loops = (p, q) => (Counter.halvings(p), Counter.halvings(q))
