module M = {
  let total = [1, 2]->Array.length
}
let total = {
  let total = ref(M.total)
  for i in 1 to 3 {
    total := total.contents + i
  }
  total.contents
}
