type rec g<_> = I(int): g<int> | S(string): g<string>

let f = (type b, v: b) =>
  switch v {
  | I(_) | S(_) => 1
  }
