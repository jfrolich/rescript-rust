// The arguments stand in every order, so that one of them can have the number
// of a variable of the inlined function.
let from = (p, q) => Loops.from(q, p)
let fromSecond = (k, n) => Loops.from(n, k)
let fromLocal = (p, k) => {
  let n = p(1)
  Loops.from(n, k)
}
let downTo = (k, m, n) => Loops.downTo(n, m, k)
let downToSwapped = (m, n, k) => Loops.downTo(n, m, k)
let computed = (k, m, n) => Loops.computed(n, m, k)
let computedSwapped = (m, n, k) => Loops.computed(n, m, k)
