type rec g<_> = I(int): g<int> | S(string): g<string>

let f = (type b, v: [#T(b)]) =>
  switch v {
  | #T(S(q)) => q
  | _ => "other"
  }
