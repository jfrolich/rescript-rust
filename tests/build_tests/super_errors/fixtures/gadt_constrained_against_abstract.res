type rec c<'a> = C(int): c<array<int>> constraint 'a = array<'b>

let f = (type b, v: b) =>
  switch v {
  | C(q) => q
  }
