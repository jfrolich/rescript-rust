// A closure that assigns the variable leaves the body before its value is read.
type bumps = {bump: unit => unit}

@inline
let kept = (a, reg) => {
  let s = ref(a)
  reg(() => s := s.contents + 1)
  s.contents
}

@inline
let keptInRecord = (a, reg) => {
  let s = ref(a)
  reg({bump: () => s := s.contents + 1})
  s.contents
}

@inline
let keptInArray = (a, reg) => {
  let s = ref(a)
  reg([() => s := s.contents + 1])
  s.contents
}

@inline
let looped = (a, run) => {
  let t = ref(a)
  for i in 0 to 1 {
    t := t.contents + i
    run()
  }
  t.contents
}

// A block holds the value from before the assignments.
type held = {value: int, extra: int}

@inline
let before = (a, m) => {
  let s = ref(a)
  let old = (s.contents, m)
  for i in 0 to 1 {
    s := s.contents + i + 1
  }
  let (x, _) = old
  x * 100 + s.contents
}

@inline
let beforeInRecord = (a, m, run) => {
  let s = ref(a)
  let old = {value: s.contents, extra: m}
  for _ in 0 to 1 {
    run(() => s := s.contents + 1)
  }
  old.value * 100 + s.contents
}

@inline
let beforeInArray = (a, m, run) => {
  let s = ref(a)
  let old = [s.contents, m]
  for _ in 0 to 1 {
    run(() => s := s.contents + 1)
  }
  Array.getUnsafe(old, 0) * 100 + s.contents
}
