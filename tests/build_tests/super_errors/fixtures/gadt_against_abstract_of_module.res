type rec g<_> = I(int): g<int> | S(string): g<string>
module M: {
  type t
} = {
  type t = g<int>
}

let f = (v: M.t) =>
  switch v {
  | S(q) => q
  | _ => "other"
  }
