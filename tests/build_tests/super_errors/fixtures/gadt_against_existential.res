// The type an existential stands for can be any: `v` may be no `g` at all.
type rec g<_> = I(int): g<int> | S(string): g<string>
type rec e = E('b): e
type other = O(int) | P

let f = (x: e) =>
  switch x {
  | E(v) =>
    switch v {
    | S(q) => q
    | _ => "other"
    }
  }

let wrong = f(E((O(5): other)))
