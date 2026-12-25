// Reads of tuples, records and variants bound in the same scope, and the
// declarations that nothing uses.
type rec group = {a: unit => int, b: int, c: unit => int}
type point = {x: int, y: int, label: string}
type shape = Circle(int, int) | Square(int, int)
@val external ext: 'a => unit = "ext"
@val external make: unit => int = "make"
let fst = ((a, _)) => a
let snd = ((_, b)) => b

let elements = (a, b) => {
  let t = (a, make(), "text", true)
  let (p, q, r, s) = t
  ext(p)
  ext(q)
  ext(r)
  ext(s)
  ext(t)
  () => (p, q, r, s)
}

let nested = (a, b) => {
  let inner = (a, b, make())
  let outer = (inner, {x: a, y: make(), label: "l"})
  let ((p, _, q), point) = outer
  ext(outer)
  ext(point.y + p + q)
  () => point.x
}

let reread = (a, b) => {
  let y = (a, b)
  let x = (y, fst(y))
  ext(y)
  ext(x)
  ext(x->fst->snd)
}

// The reads in `f` and in `x` stand before the end of the declaration of `x`.
let recursive = z => {
  let rec f = () => {
    ext(z)
    x.a() + 1
  }
  and x = {
    a: () => {
      ext(z)
      f() + x.c()
    },
    b: 2,
    c: () => {
      ext(z)
      x.a()
    },
  }
  and w = {
    a: () => {
      ext(z)
      x.a()
    },
    b: 3,
    c: () => {
      ext(z)
      x.c()
    },
  }
  ext(f)
  ext(x)
  ext(w)
  ext(x.a)
  ext(w.c)
  () => x.c()
}

// `f` is used once, after `x`.
let moved = z => {
  let rec f = q => {
    ext(q)
    ext(q)
    ext(x.a)
    ext(x)
    1
  }
  and x = {
    a: () => {
      ext(z)
      3
    },
    b: 2,
    c: () => {
      ext(z)
      4
    },
  }
  ext(x)
  f(z)
}

let changed = n => {
  let i = ref(n)
  let before = (i.contents, make())
  i := i.contents + 1
  ext(i.contents)
  let (old, _) = before
  ext(before)
  () => old
}

let variant = (flag, n) => {
  let shape = flag ? Circle(n, make()) : Square(make(), n)
  let known = Circle(n, make())
  ext(known)
  switch (shape, known) {
  | (Circle(r, _), Circle(_, s)) => r + s
  | (Square(w, h), _) => w * h
  | (Circle(r, _), Square(_)) => r
  }
}

let dead = (a, b) => {
  let _unused = (a, b)
  let effect = (make(), a)
  let _ = effect
  let g = (_, q) => ext(q)
  let once = make()
  g(once, b)
}

let exported = (make(), 2)
let (first, second) = exported
let reads = () => (first, second, fst(exported))
