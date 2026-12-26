@inline
let from = (n, k) => {
  k(n)
  for i in n to n + 1 {
    k(i)
  }
}

@inline
let downTo = (n, m, k) => {
  k(m)
  for i in n downto m {
    k(i)
  }
}

@inline
let computed = (n, m, k) =>
  for i in {
    let start = n - m
    start * 2
  } to n {
    k(i)
  }
