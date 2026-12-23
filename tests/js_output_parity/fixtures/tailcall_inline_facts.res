// What the tail-call pass decides about a function reaches its declaration,
// and the parameters of a loop are the ones its lowering copied.
@val external ext: 'a => bool = "ext"
@val external use: 'a => unit = "use"
@val external num: 'a => int = "num"
@val external arr: 'a => array<int> = "arr"
@val external str: 'a => string = "str"

// The function is spliced inside a function literal in the head of a
// statement: its declaration goes, wherever the literal stands.
let inIf = () =>
  if ext(y => {
    let rec go = n => if n > 0 { go(n - 1) }
    go(y)
  }) {
    use(1)
  }
let inWhile = () =>
  while ext(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) {
    use(1)
  }
let inFirst = () =>
  for i in num(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) to 3 {
    use(i)
  }
let inBound = () =>
  for i in 0 to num(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) {
    use(i)
  }
let inOf = () =>
  for x of arr(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) {
    use(x)
  }
let inInt = () =>
  switch num(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) {
  | 1 => use(1)
  | 2 => use(2)
  | _ => use(3)
  }
let inString = () =>
  switch str(y => {
    let f = n => { use(n); num(n + 1) }
    f(y)
  }) {
  | "a" => use(1)
  | "b" => use(2)
  | _ => use(3)
  }
// The branch with the self call is folded away while the loop is lowered. The
// loop keeps the copy of its parameter.
let folded = y => {
  let rec go = n => { use(n); if "a" == "b" { go(n + 1) } else { num(n) } }
  use(1)
  go(y)
}
let foldedOne = (y, z) => {
  let rec go = (n, k, m) => { use(k); if 'a' == 'b' { go(n + 1, k, m) } else if ext(m) { go(n, k, m + 1) } else { num(n) } }
  use(1)
  go(y, z, 1)
}
let foldedConst = () => {
  let rec go = n => { use(n); if 1n == 2n { go(n + 1) } else { num(n) } }
  use(1)
  go(0)
}
