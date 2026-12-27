// Reads of a variable before and after its assignments.
type held = {value: int, extra: int}
@val external find: int => Nullable.t<int> = "find"

@inline
let alias = (a, m, k) => {
  let s = ref(a)
  let old = s.contents
  s := k(old)
  s := k(s.contents)
  old * 1000 + s.contents
}

@inline
let tuple = (a, m, k) => {
  let s = ref(a)
  let old = (s.contents, m)
  s := k(s.contents)
  s := k(s.contents)
  let (x, y) = old
  x * 1000 + s.contents + y + x
}

@inline
let record = (a, m, k) => {
  let s = ref(a)
  let old = {value: s.contents, extra: m}
  s := k(s.contents)
  s := k(s.contents)
  old.value * 1000 + s.contents + old.extra + old.value
}

@inline
let option = (a, m, k) => {
  let s = ref(a)
  let old = Some(s.contents)
  s := k(s.contents)
  s := k(s.contents)
  switch old {
  | Some(x) => x * 1000 + s.contents
  | None => -1
  }
}

@inline
let closure = (a, m, k) => {
  let s = ref(a)
  let old = s.contents
  let read = () => old
  s := k(old)
  s := k(s.contents)
  read() * 1000 + s.contents
}

@inline
let swap = (a, m, k) => {
  let s = ref(a)
  let u = ref(m)
  for _ in 0 to 2 {
    let t = s.contents
    s := u.contents
    u := t
    s := k(s.contents)
  }
  s.contents * 1000 + u.contents
}

@inline
let truth = (a, m, k) => {
  let s = ref(a)
  let on = ref(true)
  if k(m) > 0 {
    on := false
  }
  s := k(s.contents)
  on.contents ? 1000 + s.contents : s.contents
}

@inline
let someOrNone = (a, m, k) => {
  let s = ref(a)
  let o = ref(Some(m))
  if k(m) > 0 {
    o := None
  }
  s := k(s.contents)
  switch o.contents {
  | Some(x) => x * 1000 + s.contents
  | None => s.contents
  }
}

@inline
let block = (a, m, k) => {
  let s = ref(a)
  let o = ref((m, 1))
  if k(m) > 0 {
    o := (s.contents, 2)
  }
  s := k(s.contents)
  let (x, y) = o.contents
  x * 1000 + s.contents * y
}

@inline
let pattern = (a, m, k) => {
  let s = ref(a)
  let o = ref((m, s.contents))
  let (x, y) = o.contents
  o := (k(x), k(y))
  let (z, w) = o.contents
  s := k(1)
  x + y * 10 + z * 100 + w * 1000 + s.contents
}

@inline
let callee = (a, m, k) => {
  let s = ref(a)
  let h = ref(k)
  let g = h.contents
  h := (x => x + 50)
  s := k(1)
  g(m) * 1000 + h.contents(m) + s.contents
}

@inline
let nullable = (a, m, k) => {
  let s = ref(a)
  let o = ref(Nullable.toOption(find(m)))
  s := k(s.contents)
  if s.contents > 0 {
    o := Some(k(1))
  }
  switch o.contents {
  | Some(x) => x * 1000 + s.contents
  | None => s.contents
  }
}

@inline
let unread = (a, m, k) => {
  let s = ref(a)
  let on = false
  s := k(s.contents)
  s := k(m)
  on ? s.contents : m
}

@inline
let passed = (a, m, k) => {
  let s = ref(a)
  let read = (x, y) => {
    s := k(y)
    x + y
  }
  read(s.contents, m) * 1000 + s.contents
}

@inline
let start = (a, m, k) => {
  let s = ref(a)
  k(a)->ignore
  for i in a to a + 2 {
    s := s.contents * 2 + k(i)
  }
  s.contents + m
}
