// The clauses of the switch keep their locations when `f` is spliced and its
// parameter replaced: the inline source map holds a mapping for each `case`.
@val external use: 'a => unit = "use"
@val external num: 'a => int = "num"

let clause = (s, y) => {
  let f = (s, n) =>
    switch s {
    | "a" =>
      use(n)
      num(1)
    | "b" =>
      use(n)
      num(2)
    | "c" =>
      use(n)
      num(3)
    | _ => 0
    }
  use(1)
  f(s, y)
}
