type t = {"a": 'self, "b": int} as 'self
let g = (x: t) => x["a"]["a"]["b"]
let k: string = g
