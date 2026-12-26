let f = () => {
  let g = {
    let h = {
      module L = {module type S = {let v: int}}
      let k = (x: module(L.S)) => {module M = unpack(x)
M.v}
      {let z = k
z}
    }
    h
  }
  g
}
