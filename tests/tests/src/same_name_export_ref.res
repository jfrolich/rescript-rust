let r = ref(1)
module M = {
  let contents = r.contents
}
r := 5
let contents = r.contents
