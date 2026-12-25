// Local functions that nothing calls but they themselves, in the tail, beside a
// recursive value, which keeps the group in the Lambda term. They are dropped;
// `half`, whose second call is no tail call, and `used` stay.
type rec cell = {w: int, self: int => cell}
@val external log: int => unit = "log"
@val external later: (unit => int) => int = "later"
let pair = a => {
  let rec c: cell = {w: a, self: _ => c}
  and f = n => n <= 0 ? a : g(n - 1)
  and g = n => n <= 0 ? 7 : f(n - 1)
  c.w
}
let three = a => {
  let rec c: cell = {w: a, self: _ => c}
  and f = n => n <= 0 ? a : g(n - 1)
  and g = n => { log(n); h(n - 1) }
  and h = n => n <= 0 ? 7 : f(n - 1)
  c.w
}
let own = a => {
  let rec c: cell = {w: a, self: _ => c}
  and f = n => later(() => f(n - 1))
  c.w
}
let helper = a => {
  let k = n => { log(n); log(a); n }
  let rec c: cell = {w: a, self: _ => c}
  and f = n => n <= 0 ? k(n) : g(n - 1)
  and g = n => n <= 0 ? 7 : f(n - 1)
  c.w
}
let half = a => {
  let rec c: cell = {w: a, self: _ => c}
  and f = n => n <= 0 ? a : g(n - 1)
  and g = n => n <= 0 ? 7 : 1 + f(n - 1)
  c.w
}
let used = a => {
  let rec c: cell = {w: a, self: _ => {log(f(a)); c}}
  and f = n => n <= 0 ? a : g(n - 1)
  and g = n => n <= 0 ? 7 : f(n - 1)
  c.w
}
