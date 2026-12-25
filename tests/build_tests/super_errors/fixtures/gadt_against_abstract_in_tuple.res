type rec g<_> = I(int): g<int> | S(string): g<string>

let f = (type b, v: (b, int)) =>
  switch v {
  | (S(q), 1) => q
  | _ => "other"
  }
