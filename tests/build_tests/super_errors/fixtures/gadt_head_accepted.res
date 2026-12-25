// The head is the constructor's type: written, abbreviated, equated, unknown,
// and with a constrained parameter.
type rec g<_> = I(int): g<int> | S(string): g<string>
type h<'a> = g<'a>
type rec eq<_, _> = Refl: eq<'a, 'a>
type rec c<'a> = C(int): c<array<int>> constraint 'a = array<'b>

let written = (type b, v: g<b>): string =>
  switch v {
  | S(q) => q
  | I(_) => "int"
  }
let abbreviated = (type b, v: h<b>): string =>
  switch v {
  | S(q) => q
  | I(_) => "int"
  }
let equated = (type b, w: eq<b, g<string>>, v: b): string =>
  switch w {
  | Refl =>
    switch v {
    | S(q) => q
    }
  }
let unknown = v =>
  switch v {
  | S(q) => q
  | _ => "other"
  }
let constrained = (type b, v: c<array<b>>): int =>
  switch v {
  | C(q) => q
  }
