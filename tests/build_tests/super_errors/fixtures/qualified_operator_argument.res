module M = {
  let \"+" = (a: int, _b: string) => a
}
let x = M.\"+"(1, 2)
