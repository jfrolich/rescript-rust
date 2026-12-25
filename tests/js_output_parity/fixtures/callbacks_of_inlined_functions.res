// A callback with helper functions of its own, passed to a function that is
// inlined at its only call. The functions in the callback stay as they are
// written: a list is mapped from its end, so `b` is taken before the pass came
// to its declaration, and the callback is an argument, which is not mapped.
@val external c: int => bool = "c"
@val external w: int => unit = "w"
@val external run: (int => int) => int = "run"

let chain = x => {
  let d = (cb, n) =>
    if c(n) {
      w(n)
      run(cb)
    } else {
      run(cb)
    }
  let b = n => {
    w(n)
    d(y => {
      let rec p = m =>
        if c(m) {
          q(m - 1)
        } else {
          m
        }
      and q = k => {
        w(k)
        if c(k) {
          p(k)
        } else {
          0
        }
      }
      p(y)
    }, n)
  }
  if c(x) {
    b(x)
  } else {
    x
  }
}

let straight = x => {
  let d = (cb, n) => {
    w(n)
    run(cb)
  }
  let b = n => {
    w(n)
    d(y => {
      let rec loop = m =>
        if c(m) {
          step(m - 1)
        } else {
          m
        }
      and step = k => {
        w(k)
        loop(k)
      }
      loop(y)
    }, n)
  }
  b(x)
}

let direct = x => {
  let d = (cb, n) => {
    w(n)
    if c(n) {
      run(cb)
    } else {
      run(cb) + 1
    }
  }
  if c(x) {
    w(x)
    d(y => {
      let rec loop = m =>
        if c(m) {
          step(m - 1)
        } else {
          m
        }
      and step = k => {
        w(k)
        loop(k)
      }
      loop(y)
    }, x)
  } else {
    x
  }
}
