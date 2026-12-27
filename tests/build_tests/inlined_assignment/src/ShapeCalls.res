// The arguments are variables of the caller, or its parameters, in another order.
let aliasLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.alias(r, q, g)
}
let aliasParams = (k, m, a) => Shapes.alias(a, m, k)
let tupleLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.tuple(r, q, g)
}
let tupleParams = (k, m, a) => Shapes.tuple(a, m, k)
let recordLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.record(r, q, g)
}
let recordParams = (k, m, a) => Shapes.record(a, m, k)
let optionLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.option(r, q, g)
}
let optionParams = (k, m, a) => Shapes.option(a, m, k)
let closureLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.closure(r, q, g)
}
let closureParams = (k, m, a) => Shapes.closure(a, m, k)
let swapLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.swap(r, q, g)
}
let swapParams = (k, m, a) => Shapes.swap(a, m, k)
let truthLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.truth(r, q, g)
}
let truthParams = (k, m, a) => Shapes.truth(a, m, k)
let someOrNoneLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.someOrNone(r, q, g)
}
let someOrNoneParams = (k, m, a) => Shapes.someOrNone(a, m, k)
let blockLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.block(r, q, g)
}
let blockParams = (k, m, a) => Shapes.block(a, m, k)
let patternLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.pattern(r, q, g)
}
let patternParams = (k, m, a) => Shapes.pattern(a, m, k)
let calleeLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.callee(r, q, g)
}
let calleeParams = (k, m, a) => Shapes.callee(a, m, k)
let nullableLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.nullable(r, q, g)
}
let nullableParams = (k, m, a) => Shapes.nullable(a, m, k)
let unreadLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.unread(r, q, g)
}
let unreadParams = (k, m, a) => Shapes.unread(a, m, k)
let passedLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.passed(r, q, g)
}
let passedParams = (k, m, a) => Shapes.passed(a, m, k)
let startLocals = (p, k) => {
  let r = p(1)
  let q = p(2)
  let g = k(r)
  Shapes.start(r, q, g)
}
let startParams = (k, m, a) => Shapes.start(a, m, k)
