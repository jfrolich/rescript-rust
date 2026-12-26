let f = () => {
  module L = {module type S = {let v: int}
exception E(module(S))}
  try {ignore(1); None} catch {| L.E(x) => Some(x) | _ => None}
}
