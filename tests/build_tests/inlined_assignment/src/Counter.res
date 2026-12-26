@inline
let sum = (start, extra) => {
  let s = ref(start)
  for i in 0 to 2 {
    s := s.contents + i
  }
  s.contents + extra
}

// The loop ends only when the copy writes the variable it reads.
@inline
let halvings = n => {
  let rest = ref(n)
  let count = ref(0)
  while rest.contents > 1 && count.contents < 100 {
    rest := rest.contents / 2
    count := count.contents + 1
  }
  count.contents
}
