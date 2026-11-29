type a<'\"1a"> = {x: '\"1a"}
type b = {...a<int>, y: int}
let v: b = {x: "s", y: 1}
