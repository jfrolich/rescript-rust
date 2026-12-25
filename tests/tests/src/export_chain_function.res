let f = x => x + 1
let f = {
  let f = ref(f)
  if f.contents(1) == 2 {
    f := (x => x * 10)
  }
  f.contents
}
