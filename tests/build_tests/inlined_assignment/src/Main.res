let once = p => Counter.sum(p, 1)
let twice = (p, q) => (Counter.sum(p, 1), Counter.sum(q, 2))
let inCallback = (p, items) => {
  let first = Counter.sum(p, 0)
  items->Array.map(item => Counter.sum(item, first))
}
let loops = (p, q) => (Counter.halvings(p), Counter.halvings(q))

let late = (p, reg, run) => (Escaping.kept(p, reg), Escaping.looped(p, run))
let lateRecord = (p, reg, run) => (Escaping.keptInRecord(p, reg), Escaping.looped(p, run))
let lateArray = (p, reg, run) => (Escaping.keptInArray(p, reg), Escaping.looped(p, run))
let lateInLoop = (p, reg, run) => (
  Escaping.kept(p, reg),
  {
    for _ in 0 to 2 {
      run()
    }
    p
  },
)
let old = p => Escaping.before(p, 2)
let oldRecord = (p, run) => Escaping.beforeInRecord(p, 2, run)
let oldArray = (p, run) => Escaping.beforeInArray(p, 2, run)
