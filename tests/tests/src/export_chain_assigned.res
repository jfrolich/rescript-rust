// The last `n` is a variable that is assigned: its value is not that of the
// `n` it starts from.
%%raw(`globalThis.exportChainSeed = 3`)
@val external seed: int = "exportChainSeed"
let n = seed
let n = {
  let n = ref(n)
  for i in 1 to 3 {
    n := n.contents * 2 + i
  }
  n.contents
}
let twice = () => n * 2
