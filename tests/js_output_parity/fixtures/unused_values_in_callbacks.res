// Values with an effect that nothing uses, in callbacks. The pass that inlines
// a function maps neither the value of an unused declaration nor the arguments
// of the call it inlines. An unused declaration in there becomes a statement
// one pass later, and what stands in it stays as it is written: `later(t.y)`
// and not `later(t_y)`, and a record is not taken apart.
type s = {a: int, b: int}
type t = {x: int, y: int}
@val external one: int => int = "one"
@val external pair: (int, int) => int = "pair"
@val external later: (unit => int) => int = "later"

let argument = (n, s: s) => {
  let run = k => {
    let x = later(k)
    let y = later(k)
    pair(x, y)
  }
  switch n {
  | 0 =>
    run(() => {
      let t = {x: s.a, y: one(1)}
      let u = one(t.y)
      ignore(u)
      pair(t.y, t.x)
    })
  | _ => 0
  }
}

let nested = (s: s) => {
  let u = later(() => {
    let t = {x: s.a, y: one(1)}
    let w = one(t.y)
    ignore(w)
    pair(t.y, t.x)
  })
  ignore(u)
  1
}

let whole = (n, s: s) => {
  let run = k => {
    let x = later(k)
    let y = later(k)
    pair(x, y)
  }
  switch n {
  | 0 =>
    run(() => {
      let u = later(() => {
        let t = {x: s.a, y: one(1)}
        pair(t.y, t.x)
      })
      ignore(u)
      1
    })
  | _ => 0
  }
}

let reached = (s: s) => {
  let t = {x: s.a, y: one(1)}
  let u = later(() => {
    let r = {x: one(t.y), y: s.b}
    pair(r.x, t.x)
  })
  ignore(u)
  pair(t.y, t.x)
}
